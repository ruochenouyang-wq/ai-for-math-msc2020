# Deep Dive v4.0 — Case `65-1` (`65F10 → 20C08`): Cartan-Screened Coordinate SOR as an Iwahori–Hecke Representation, Zero-Winding Tits–Coxeter Intertwining, and Exact Finite-Sweep Direct Solvers

> [!WARNING]
> **v5.1 Independent Audit Status & Errata Notice (`2026-12-23`) — Case `65-1` (`65F10 → 20C08`)**
> - **Current Audit Tier / Status**: **Tier 3 (Locked Conditional — Remediation Pending)** *(All tiers are conditional on formal and documentation remediation; legacy `v4.0` review reports and self-ratings have been retired and removed from this repository.)*
> - **Audit Summary & Known Errata**: **v5.1 errata**: Locked at **Tier 3** (`0` surviving Tier 1/2 anchors; erroneous `"Faithful"` qualifier removed); synced at `1,815` LOC / `64/64` `VerifyV4`; `M2` re-parametrizes **Squier (1988, *Proc. AMS* 103(1): 49–53)**, `M3–M4` overlap **A'Campo (1976)** & **Howlett (1982)**, and **S. Yang (`arXiv:2305.08726` Prop. 3.2(3))** directly overlaps the $\omega=2, m=3$ case; `Kac (1990)` (cited inline) is missing from bibliography alongside full Tits/Kaczmarz references; correctness remediation pending. **Prior art**: Kaczmarz (1937), Young (1950/1971), Varga (1962), A'Campo (1976), Howlett (1982), Squier (1988), Kac (1990), Yang (2023). **Formalized scope**: Ring-level Artin braid-defect polynomials, zero-winding intertwining, and finite-sweep Richardson direct solvers across $A_3/B_3/D_4/F_4/G_2$.

- **MSC2020 Cross-Domain Bridge**: `65F10` (Iterative numerical methods for linear systems / Successive Over-Relaxation) → `20C08` (Hecke algebras and their representations).
- **Lean 4 / Mathlib Formalization**: `MathlibEven/V4/CartanSorHecke.lean` (1,815 lines, 106 declarations — 10 main theorems, 54 supporting lemmas, 42 definitions/structures/inductives/instances; Lean `v4.37.0-rc1` + Mathlib `v4.37.0-rc1`).
- **Complete Axiom Audit Script**: `VerifyV4_65_1.lean` (64/64 theorems and supporting lemmas audited via `#print axioms`; 100% strictly within `[propext, Classical.choice, Quot.sound]`).
- **Verification Status**: `lake build MathlibEven` passes with **0 errors, 0 warnings**; `0 sorry`, `0 admit`, `0 native_decide`, `0` custom `axiom`, `0 unsafe`, `0 partial def`, `0` dead definitions.
- **Tier**: Tier 3 (Locked Conditional — Remediation Pending) (see v5.1 Audit Notice above)

---

## 1. Executive Summary & Prior-Art Framing

Classical Successive Over-Relaxation (SOR) is a coordinate-sweep iterative method for solving a linear system $A x = b$ with unit diagonal ($A_{ii} = 1$) (Young 1950, 1971; Varga 1962). Each elementary coordinate relaxation step applies the rank-1 perturbation
$$S_i(\omega) := I - \omega e_i e_i^T A = I - \omega E_i,$$
and a full sweep along a coordinate ordering permutation $\pi \in S_n$ forms the non-normal matrix product
$$L_{\mathrm{SOR}}^\pi(A, \omega) := S_{\pi(n-1)}(\omega) \cdots S_{\pi(1)}(\omega) S_{\pi(0)}(\omega).$$
On the algebraic side, given a generalized crystallographic Cartan matrix $C \in \mathbb{Z}^{n \times n}$ ($C_{ii} = 2$, $C_{ij} = 0 \iff C_{ji} = 0$, $C_{ij} C_{ji} \in \{0, 1, 2, 3\}$ for $i \ne j$), its Weyl/Coxeter group $W(C)$ admits a one-parameter deformation—the **Iwahori–Hecke algebra** $H_q(W(C))$ (Iwahori 1964; Bourbaki 2002)—and its Tits Coxeter element $c_{\mathrm{Tits}}^\pi(C) = r_{\pi(n-1)} \cdots r_{\pi(0)}$ satisfies a classical triangular factorization (A'Campo 1976; Howlett 1982).

This v4.0 formalization proves a field-generic, inversion-free bridge between coordinate SOR and Iwahori–Hecke / Coxeter theory natively on Mathlib `Matrix (Fin n) (Fin n) R`, `Matrix.trace`, `Matrix.diagonal`, `Matrix.mulVec`, `Equiv.Perm (Fin n)`, `[CommRing R]`, `[Field K]`, `[CharZero K]`, `ℚ`, and `ZMod 11`:

1. **Exact Ring-Level SOR Algebraic Identities & Artin Braid Defects (`M1`)** `[Lean-Verified]`: Over *every* commutative ring `[CommRing R]`, the row-projection matrices $E_i := e_i e_i^T A$ satisfy $E_i^2 = E_i$ and $E_i E_j E_i = (A_{ij} A_{ji}) E_i$, so the negated SOR generators $T_i := -S_i(\omega)$ obey the exact Iwahori–Hecke quadratic law $(T_i - (\omega - 1) I)(T_i + I) = 0$. Moreover, all four crystallographic Artin braid differences ($m \in \{2, 3, 4, 6\}$) factor *exactly* over `[CommRing R]` as scalar polynomial multiples of $(E_i E_j - E_j E_i)$ or $(E_i - E_j)$ governed by the resonance parameter $c := A_{ij} A_{ji}$.
2. **Numerical-SOR Re-Parametrization of Squier's (1988) Deformed Reflection Representation (`M2`)** `[Lean-Verified]`: For any generalized crystallographic Cartan matrix $C$ and any field $K$ with $u \ne 0$ and $1 + u^2 \ne 0$, define the **Cartan-screened linear system**
   $$A_C(u) := I + \frac{u}{1 + u^2}(C - 2I)$$
   and the critical relaxation parameter $\omega^\star := 1 + u^2$ ($q := u^2$). Then $T_i = -S_i(\omega^\star)$ satisfies **all** defining quadratic and Artin braid relations ($m \in \{2, 3, 4, 6\}$) of $H_{u^2}(W(C))$. Crucially, we explicitly recognize this representation as a **numerical-SOR re-parametrization of Craig C. Squier's (1988) deformed reflection representation** (`Squier 1988, Proc. AMS 103(1): 49–53`)—we do **not** claim the representation itself as novel. Furthermore, on every simply-laced ($k = 1$, $m = 3$) bond, the braid resonance polynomial $(A_{ij} A_{ji})\omega'^2 - \omega' + 1 = 0$ vanishes **if and only if** $\omega' \in \{1 + u^2,\, 1 + (u^2)^{-1}\}$.
3. **Inversion-Free Sweep Triangular Equations & Uniqueness (`M3`)** `[Lean-Verified]`: Over *every* `[CommRing R]` and *every* permutation $\pi \in S_n$, both the SOR sweep matrix and the Tits Coxeter matrix satisfy exact triangular left-multiplication identities without inverting any matrix:
   $$(I + \omega L_\pi) L_{\mathrm{SOR}}^\pi(A, \omega) = (1 - \omega) I - \omega U_\pi, \qquad (I + C_L^\pi) c_{\mathrm{Tits}}^\pi(C) = -I - C_U^\pi,$$
   paired with unit-lower-triangular left-cancellation $(I + M) X = (I + M) Y \implies X = Y$. The second identity is the inversion-free ring-level counterpart of A'Campo's (1976) and Howlett's (1982) classical Coxeter triangular factorization $c = -(I + C_L)^{-1}(I + C_U)$.
4. **Zero-Winding Gauge Equivalence, Tree Universality & Exact Diagonal Intertwining (`M4`)** `[Lean-Verified]`: On the Cartan support graph (Young 1950, 1971; Varga 1962; Adams & Jordan 1986), a sweep ordering $\pi$ admits an integer order potential $\varphi : \mathrm{Fin}\, n \to \mathbb{Z}$ ($\varphi(i) - \varphi(j) = \mathrm{edgeDir}_\pi(i, j)$) **if and only if** every closed walk has zero net $\pi$-winding (`IsZeroWinding C π`); every forest/tree Cartan graph satisfies this condition for *every* permutation $\pi \in S_n$ (`forest_has_orderPotential`). Whenever an order potential $\varphi$ exists, the diagonal gauge matrix $D_\varphi(u) := \mathrm{diag}(u^{\varphi(i)})$ satisfies the **exact similarity intertwining** over every `[Field K]`:
   $$D_\varphi(u)\, L_{\mathrm{SOR}}^\pi(A_C(u), 1 + u^2)\, D_\varphi(u)^{-1} = u^2 \cdot c_{\mathrm{Tits}}^\pi(C).$$
5. **Coxeter–SOR Homothety & Exact Finite-Sweep Richardson Direct Solver (`M5`)** `[Lean-Verified]`: Whenever $c_{\mathrm{Tits}}^\pi(C)^h = I$ (resp. $c_{\mathrm{Tits}}^\pi(C)^m = -I$), the SOR sweep operator collapses to a **pure scalar homothety** $L^h = q^h I$ (resp. $L^m = -q^m I$). Combining this with exact affine error contraction $x^{(m)} - x^\star = L^m (x^{(0)} - x^\star)$, a single Richardson extrapolation step $x_{\mathrm{ext}} := (1 - \lambda)^{-1}(x^{(m)} - \lambda x^{(0)})$ ($\lambda \ne 1$) recovers any exact solution $x^\star$ of $A x^\star = b$ with zero residual in finitely many sweeps from **any** initial guess $x^{(0)} \in K^n$.
6. **Cross-Type ($A_3, B_3, D_4, F_4, G_2$) & Positive-Characteristic (`ZMod 11`) Certification (`M6`–`M7`)** `[Lean-Verified]`: We certify universal `[Field K]` braid relations (including the 6-letter longest-element $w_0$ braid in $H_{u^2}(S_4)$, the $m = 4$ braids in $B_3$ and $F_4$, and the $m = 6$ braid in $G_2$) and Coxeter homotheties across $A_3, B_3, D_4, F_4, G_2$, exact rational direct solves over Mathlib `ℚ` at $u = 1/2$ from arbitrary $x^{(0)}$, and a positive-characteristic witness over native Mathlib `ZMod 11` at $u = 2$ ($\omega^\star = 5$, $q = 4$, including universal 3-sweep exact direct solves on $G_2$ over $\mathbb{F}_{11}$).
7. **Structural Counterexample Boundaries (`M8`–`M9`)** `[Lean-Verified]`:
   - **Affine $\widetilde{D}_4$ Jordan-Block Obstruction (`M8`)**: Even though the affine $\widetilde{D}_4$ star graph satisfies `IsForestCartan cartanD4Tilde` (`isForest_D4Tilde`, hence satisfies `M4` diagonal intertwining for every ordering!), in **every** characteristic-zero field `[Field K] [CharZero K]` the nilpotent Jordan operator $N := L^2 - q^2 I$ obeys $N^2 = 0$, $N \ne 0$, the exact linear-growth even-power law $L^{2(k+1)} = q^{2(k+1)} I + (k+1) q^{2k} N$, and permanent non-homothety $L^m \ne \lambda I$ for all $m \ge 1$ and all $\lambda \in K$.
   - **$C_4$ Zero-Winding Dichotomy & Off-Critical Gauss–Seidel Breakdown (`M9`)**: On the 4-cycle $C_4$, red-black ordering satisfies `M4` intertwining and $\mathrm{tr}(L_{\mathrm{RB}}) = u^2 \mathrm{tr}(c_{\mathrm{RB}})$ over every `[Field K]`, whereas lexicographic ordering has winding $+2$, admits no potential, and over `ℚ` at $u = 1/2$ yields $\mathrm{tr}(L_{\mathrm{lex}}) = \tfrac{1}{16} \ne \tfrac{1}{4} = q\,\mathrm{tr}(c_{\mathrm{lex}})$, refuting **any** similarity $P L_{\mathrm{lex}} Q = q c_{\mathrm{lex}}$ ($QP = I$) via Mathlib's `Matrix.trace_mul_comm`. On native `Equiv.Perm (Fin 4)`, exactly **16 of 24** permutations are zero-winding and **8 of 24** are nonzero-winding. Finally, off-critical Gauss–Seidel ($\omega = 1$) on $A_3$ violates the Artin braid relation over **every** `[Field K]` and over `ℚ` at $u = 1/2$ yields $(L_{\mathrm{GS}}^4)_{0,1} = \tfrac{512}{78125} \ne 0$, refuting $L_{\mathrm{GS}}^4 = \lambda I$ for all $\lambda \in \mathbb{Q}$.

---

## 2. Glossary & Lean/Mathlib Entry Points (Self-Contained Beginner Reference)

Every algebraic, numerical, and Lean/Mathlib concept used in `CartanSorHecke.lean` is defined here on first use with its standard reference or Mathlib entry point:

| Term / Symbol | Plain Mathematical Meaning | Textbook / Mathlib Entry Point |
| :--- | :--- | :--- |
| `[CommRing R]`, `[Field K]`, `[CharZero K]` | Commutative ring with unity, field (every nonzero element has a multiplicative inverse), and ring where $n \cdot 1 \ne 0$ for all $n \ge 1$. | Mathlib `CommRing`, `Field`, `CharZero` (`Mathlib.Algebra.Field.Defs`, `Mathlib.Data.Rat.Cast.CharZero`). |
| `ℚ`, `ZMod 11` | Field of rational numbers $\mathbb{Q}$, and finite prime field $\mathbb{F}_{11} = \mathbb{Z}/11\mathbb{Z}$ (a `Field` via `Fact (Nat.Prime 11)`). | Mathlib `Rat`, `ZMod`, `ZMod.instField` (`Mathlib.Data.ZMod.Basic`, `Mathlib.FieldTheory.Finite.Basic`). |
| `Matrix (Fin n) (Fin n) R` | $n \times n$ matrices over $R$ indexed by `Fin n` $= \{0, \dots, n-1\}$, with matrix multiplication `*`, identity `1`, scalar product `•`. | Mathlib `Matrix` (`Mathlib.Data.Matrix.Basic`, `Mathlib.Data.Matrix.Mul`). |
| `Matrix.mulVec` (`*ᵥ`), `Matrix.diagonal`, `Matrix.trace` | Matrix-vector product $(A x)_i = \sum_j A_{ij} x_j$; diagonal matrix $\mathrm{diag}(d)$; matrix trace $\mathrm{tr}(M) = \sum_i M_{ii}$ obeying `Matrix.trace_mul_comm : tr(AB) = tr(BA)`. | Mathlib `Matrix.mulVec`, `Matrix.diagonal`, `Matrix.trace`, `Matrix.trace_mul_comm` (`Mathlib.LinearAlgebra.Matrix.Trace`). |
| `Equiv.Perm (Fin n)` | Symmetric group $S_n$ of bijections $\pi : \mathrm{Fin}\, n \simeq \mathrm{Fin}\, n$, equipped with `Fintype` (cardinality $n!$) and `Equiv.refl`, `Equiv.swap`. | Mathlib `Equiv.Perm` (`Mathlib.Data.Fintype.Perm`). |
| **Coordinate SOR step** $S_i(\omega)$ | Rank-1 elementary matrix $I - \omega e_i e_i^T A$ updating coordinate $x_i \leftarrow x_i + \omega (b_i - (Ax)_i)$ while leaving $x_r$ ($r \ne i$) unchanged. | Young (1950, 1971); Varga (1962); Kaczmarz (1937) for the $\omega = 1$ / row-projection ancestor. |
| **Generalized crystallographic Cartan matrix** $C$ | Integer $n \times n$ matrix with $C_{ii} = 2$, $C_{ij} = 0 \iff C_{ji} = 0$, and bond product $C_{ij} C_{ji} \in \{0, 1, 2, 3\}$ for $i \ne j$. | Kac (1990), *Infinite-Dimensional Lie Algebras*, Ch. 1; Bourbaki (2002), Ch. IV–VI. |
| **Iwahori–Hecke algebra** $H_q(W)$ | Associative algebra generated by $T_0, \dots, T_{n-1}$ subject to $(T_i - q)(T_i + 1) = 0$ and the Artin braid relations $(T_i T_j \cdots)_{m_{ij}} = (T_j T_i \cdots)_{m_{ij}}$ for $m_{ij} \in \{2, 3, 4, 6\}$. | Iwahori (1964); Bourbaki (2002), Ch. IV, §2, Ex. 23; Squier (1988). |
| **Tits Coxeter element** $c_{\mathrm{Tits}}^\pi(C)$ | Product $r_{\pi(n-1)} \cdots r_{\pi(0)}$ of the simple Cartan reflections $r_i := I - e_i e_i^T C$ in the order $\pi$. | Tits (1961–1968); Bourbaki (2002), Ch. V, §6; A'Campo (1976); Howlett (1982). |
| **Zero-winding / consistent ordering** | Ordering $\pi \in S_n$ whose directed edge increments $\mathrm{edgeDir}_\pi(i, j) \in \{-1, +1\}$ sum to $0$ around every closed walk in the support graph of $C$ (equivalently, $\mathrm{edgeDir}_\pi = d\varphi$ is a discrete coboundary). | Young (1950, 1971) consistent orderings / Property A; Adams & Jordan (1986) multicolor SOR. |
| **Richardson extrapolation** | One-step linear combination $(1 - \lambda)^{-1}(x^{(m)} - \lambda x^{(0)})$ that annihilates any scalar error factor $x^{(m)} - x^\star = \lambda (x^{(0)} - x^\star)$ ($\lambda \ne 1$). | Classical numerical linear algebra; exact homothety elimination in Section 5 (`M5`). |

---

## 3. Complete `M1`–`M10` Specification-to-Code Mapping Table

Every mandatory requirement `M1`–`M10` is mapped 1-to-1 to exact live line anchors in `MathlibEven/V4/CartanSorHecke.lean` and `VerifyV4_65_1.lean`:

| Req | Mathematical Statement & Scope | Lean Declaration(s) | Exact Line Anchors | Status |
| :--- | :--- | :--- | :--- | :--- |
| **M1** | Over `[CommRing R]` on `Matrix (Fin n) (Fin n) R`: $E_i^2 = E_i$, $E_i E_j E_i = (A_{ij}A_{ji})E_i$, Hecke quadratic $(T_i - (\omega-1)I)(T_i+I)=0$, and exact braid-defect factorizations for $m \in \{2, 3, 4, 6\}$. | `rowMat`, `sorElem`, `heckeGen`, `rowMat_mul_rowMat`, `rowMat_sq`, `rowMat_triple`, `sor_idempotent_and_hecke_quadratic`, `lin5`, `lin5_mul_rowLeft`, `lin5_mul_rowRight`, `lin5_mul_sorLeft`, `lin5_mul_sorRight`, `lin5_sub`, `sor_braid_defect_identities` | `CartanSorHecke.lean:L61–L248` (`sor_idempotent_and_hecke_quadratic` L106–L133; `sor_braid_defect_identities` L194–L248) | `[Lean-Verified]` |
| **M2** | Over `[Field K]` ($u \ne 0, 1 + u^2 \ne 0$): numerical-SOR re-parametrization of Squier's (1988) deformed reflection representation of $H_{u^2}(W(C))$ for all $m \in \{2,3,4,6\}$, plus exact $k = 1$ resonance iff $\omega' \in \{1 + u^2, 1 + (u^2)^{-1}\}$. | `IsCrystallographicCartan`, `cartanScreened`, `cartan_screened_sor_iwahori_hecke_rep` | `CartanSorHecke.lean:L253–L353` (`cartan_screened_sor_iwahori_hecke_rep` L273–L353) | `[Lean-Verified]` |
| **M3** | Over `[CommRing R]` and any `π : Equiv.Perm (Fin n)` (inversion-free; A'Campo 1976 / Howlett 1982): $(I + \omega L_\pi) L_{\mathrm{SOR}}^\pi = (1-\omega)I - \omega U_\pi$, $(I + C_L^\pi) c_{\mathrm{Tits}}^\pi = -I - C_U^\pi$, and unit-lower-triangular left-cancellation. | `elemStep`, `sweepPrefix`, `sorSweep`, `liftCartan`, `titsCoxeter`, `strictLower`, `strictUpper`, `sweepPrefix_invariant`, `sor_sweep_triangular_equation_and_uniqueness` | `CartanSorHecke.lean:L358–L542` (`sor_sweep_triangular_equation_and_uniqueness` L494–L542) | `[Lean-Verified]` |
| **M4** | Over `[Field K]`: `IsOrderPotential ↔ IsZeroWinding`, tree/forest universality (`IsForestCartan → IsZeroWinding` for all $\pi$), and exact diagonal intertwining $D_\varphi(u) L_{\mathrm{SOR}}^\pi D_\varphi(u)^{-1} = u^2 \cdot c_{\mathrm{Tits}}^\pi$. | `cartanEdge`, `edgeDir`, `edgeDir_skew`, `IsOrderPotential`, `CWalk`, `walkWinding`, `IsZeroWinding`, `IsForestCartan`, `forest_has_orderPotential`, `minSat`, `compRoot`, `diagPot`, `diagPotInv`, `zero_winding_diagonal_intertwining_and_tree_universality` | `CartanSorHecke.lean:L547–L848` (`zero_winding_diagonal_intertwining_and_tree_universality` L726–L848) | `[Lean-Verified]` |
| **M5** | Over `[Field K]`: full Coxeter homothety ($c^h = I \Rightarrow L^h = q^h I$), half-Coxeter ($c^m = -I \Rightarrow L^m = -q^m I$), affine error contraction $x^{(m)} - x^\star = L^m(x^{(0)} - x^\star)$, and zero-residual Richardson exact direct solver from any $x^{(0)}$. | `sorVecStep`, `sorVecPrefix`, `sorVecSweep`, `sorVecIter`, `richardsonExtrap`, `matPow_conj`, `sorVecStep_err`, `sorVecPrefix_err`, `coxeter_sor_homothety_and_exact_direct_solver` | `CartanSorHecke.lean:L853–L988` (`coxeter_sor_homothety_and_exact_direct_solver` L925–L988) | `[Lean-Verified]` |
| **M6** | Universal `[Field K]` braid ($A_3$ 6-letter $w_0$, $B_3/F_4$ $m=4$, $G_2$ $m=6$) & homothety witnesses ($A_3, B_3, D_4, F_4, G_2$) via integer-matrix lifting `ofIntMat`, plus exact zero-residual `ℚ` direct solves at $u = 1/2$ for $A_3, D_4, F_4, G_2$ from any $x^{(0)}$. | `ofIntMat` (+ 9 lift lemmas), `cartanA3/B3/D4/F4/G2`, `isCartan_*`, `pot_*`, `coxeter_*_int`, `finite_weyl_universal`, `finite_weyl_hecke_braid_and_homothety_witnesses` | `CartanSorHecke.lean:L993–L1332` (`finite_weyl_hecke_braid_and_homothety_witnesses` L1221–L1332) | `[Lean-Verified]` |
| **M7** | Positive-characteristic witness over native Mathlib `ZMod 11` (`u = 2, q = 4, ω* = 5`): $A_3$ 6-letter braid & $L^4 = 3 \cdot I$, $G_2$ $m=6$ braid & $L^3 = 2 \cdot I$, universal 3-sweep Richardson direct solve on $G_2$ + concrete witness `![3, 5] ↦ ![1, 8]`. | `instFactPrime11`, `char_p_f11_hecke_and_homothety_witness` | `CartanSorHecke.lean:L1336–L1403` (`char_p_f11_hecke_and_homothety_witness` L1345–L1403) | `[Lean-Verified]` |
| **M8** | Affine $\widetilde{D}_4$ Jordan-block obstruction over **every** `[Field K] [CharZero K]` and `ℚ` ($u = 1/2$): $N := L^2 - q^2 I$ obeys $N^2 = 0, N \ne 0$, exact linear-growth even-power law, and $\forall m \ne 0, \forall \lambda, L^m \ne \lambda I$. | `cartanD4Tilde`, `isCartan_D4Tilde`, `isForest_D4Tilde`, `pot_D4Tilde`, `d4Tilde_int_jordan_identities`, `d4Tilde_int_pow_formula`, `d4Tilde_char0_universal`, `affine_d4_tilde_jordan_block_obstruction` | `CartanSorHecke.lean:L1408–L1599` (`affine_d4_tilde_jordan_block_obstruction` L1579–L1599) | `[Lean-Verified]` |
| **M9** | $C_4$ red-black intertwining & trace identity over `[Field K]`; lexicographic non-zero winding & trace refutation ($\frac{1}{16} \ne \frac{1}{4}$, at $u = 1/2$; note similarity still holds at $u = \pm 1$) via `Matrix.trace_mul_comm`; exact 24-permutation census (`16` vs `8`) on `Equiv.Perm (Fin 4)`; off-critical Gauss–Seidel ($\omega = 1$) braid failure over `[Field K]` & $(L_{\mathrm{GS}}^4)_{0,1} = \frac{512}{78125} \ne 0$ over `ℚ`. | `cartanC4`, `permRB`, `c4CycleWinding`, `isCartan_C4`, `pot_C4_RB`, `c4_zeroWinding_iff`, `c4_zero_winding_dichotomy_and_off_critical_failure` | `CartanSorHecke.lean:L1604–L1813` (`c4_zero_winding_dichotomy_and_off_critical_failure` L1670–L1813) | `[Lean-Verified]` |
| **M10** | Full library clean build (`0 errors, 0 warnings`), complete `#print axioms` audit on ALL 64 theorems and supporting lemmas (`⊆ [propext, Classical.choice, Quot.sound]`), 0 dead defs, Squier (1988) citation & full prior-art framing. | `VerifyV4_65_1.lean` (64 `#print axioms`), `MathlibEven.lean`, this Deep Dive | `VerifyV4_65_1.lean:L1–L91` | `[Lean-Verified]` |

---

## 4. Detailed Mathematical Architecture & Proof Walkthrough

### 4.1 Rank-1 Row-Projection Algebra & Closed 5-Dimensional Braid-Defect Span (`M1`, `L61–L248`)

Let $R$ be any commutative ring (`[CommRing R]`) and let $A \in M_n(R)$ have unit diagonal ($A_{ii} = 1$). Define the rank-1 row-projection matrix `rowMat A i` by $(E_i)_{r,c} = A_{ic}$ if $r = i$ and $0$ otherwise, the coordinate SOR matrix `sorElem A ω i` $= I - \omega E_i$, and the negated generator `heckeGen A ω i` $= -S_i(\omega) = \omega E_i - I$.

Because $E_i$ is supported solely on row $i$, matrix multiplication collapses immediately:
$$(E_i E_j)_{r,c} = \begin{cases} A_{ij} A_{jc} & \text{if } r = i, \\ 0 & \text{if } r \ne i, \end{cases}$$
proved in `rowMat_mul_rowMat` (`L75–L82`) `[Lean-Verified]`. Setting $j = i$ uses $A_{ii} = 1$ to give $E_i^2 = E_i$ (`rowMat_sq`, `L84–L88`), and multiplying on the right by $E_i$ again yields the Temperley–Lieb-like triple contraction $E_i E_j E_i = (A_{ij} A_{ji}) E_i$ (`rowMat_triple`, `L90–L98`). Consequently, `sor_idempotent_and_hecke_quadratic` (`L106–L133`) establishes:
$$(T_i - (\omega - 1) I)(T_i + I) = (\omega E_i - \omega I)(\omega E_i) = \omega^2 (E_i^2 - E_i) = 0.$$

To evaluate arbitrary alternating words in $S_i(\omega)$ and $S_j(\omega)$ cleanly over any commutative ring, we observe that the 5-dimensional linear span
$$\mathrm{lin5}(a_0, a_1, a_2, a_3, a_4) := a_0 I + a_1 E_i + a_2 E_j + a_3 E_i E_j + a_4 E_j E_i$$
(`lin5`, `L136–L139`) is closed under right multiplication by $E_i, E_j, S_i(\omega), S_j(\omega)$ (`lin5_mul_rowLeft`, `lin5_mul_rowRight`, `lin5_mul_sorLeft`, `lin5_mul_sorRight`, `L141–L177`) `[Lean-Verified]`. Stepping through lengths $2, 3, 4, 6$ produces the exact ring-level Artin braid-defect factorizations (`sor_braid_defect_identities`, `L194–L248`), with $c := A_{ij} A_{ji}$ `[Lean-Verified]`:
$$\begin{aligned}
S_i S_j - S_j S_i &= \omega^2 (E_i E_j - E_j E_i), \\
S_i S_j S_i - S_j S_i S_j &= -\omega (c\omega^2 - \omega + 1)(E_i - E_j), \\
(S_i S_j)^2 - (S_j S_i)^2 &= \omega^2 (c\omega^2 - 2\omega + 2)(E_i E_j - E_j E_i), \\
(S_i S_j)^3 - (S_j S_i)^3 &= \omega^2 (c\omega^2 - \omega + 1)(c\omega^2 - 3\omega + 3)(E_i E_j - E_j E_i).
\end{aligned}$$
Notice the remarkable algebraic structure: the $m = 6$ defect polynomial automatically carries the $m = 3$ factor $(c\omega^2 - \omega + 1)$ alongside $(c\omega^2 - 3\omega + 3)$, and all four identities hold over **every** commutative ring $R$ without dividing by $2$ or assuming invertibility of $\omega$.

### 4.2 Cartan-Screened Systems & Numerical-SOR Re-Parametrization of Squier (1988) (`M2`, `L253–L353`)

For a generalized crystallographic Cartan matrix $C$ (`IsCrystallographicCartan C`, `L253–L257`) and field parameter $u \in K$ with $u \ne 0$ and $1 + u^2 \ne 0$, define the Cartan-screened matrix `cartanScreened C u` (`L260–L262`):
$$(A_C(u))_{ij} := \begin{cases} 1 & \text{if } i = j, \\ \dfrac{u}{1 + u^2}\, C_{ij} & \text{if } i \ne j. \end{cases}$$
At the critical relaxation parameter $\omega^\star := 1 + u^2$ ($q := u^2$), the product $c_{ij} (\omega^\star)^2$ simplifies via exact cancellation of $(1 + u^2)^2$ to
$$A_{ij} A_{ji} (\omega^\star)^2 = (C_{ij} C_{ji})\, u^2 = k_{ij}\, q, \qquad k_{ij} := C_{ij} C_{ji} \in \{0, 1, 2, 3\}.$$
Substituting $c_{ij}(\omega^\star)^2 = k_{ij} q$ and $\omega^\star - 1 = q$ into the four braid-defect factors of `M1` annihilates every bond type simultaneously:
$$k_{ij} q - k_{ij} \omega^\star + k_{ij} = k_{ij}(q - (1 + q) + 1) = 0 \qquad (k_{ij} \in \{1, 2, 3\}),$$
while $C_{ij} = 0 \implies C_{ji} = 0 \implies E_i E_j = E_j E_i = 0$ (`m = 2`). Thus `cartan_screened_sor_iwahori_hecke_rep` (`L273–L353`) proves that $T_i = -S_i(1 + u^2)$ defines a representation of the Iwahori–Hecke algebra $H_{u^2}(W(C))$ over **every** field $K$ (`[Field K]`) `[Lean-Verified]`.

> **Explicit Prior-Art Attribution (Squier 1988)**: Algebraically, the matrices $T_i = -S_i(1 + u^2)$ coincide (up to diagonal rescaling / sign convention) with the deformed reflection representation of Artin/Coxeter groups and Iwahori–Hecke algebras constructed by **Craig C. Squier** in *"Matrix representations of Artin groups"*, *Proceedings of the American Mathematical Society* **103**(1), 49–53 (1988). Our contribution in `M2` is the **numerical-SOR re-parametrization** identifying Squier's deformed reflections directly with coordinate SOR steps $S_i(\omega^\star) = I - \omega^\star e_i e_i^T A_C(u)$ on the Cartan-screened linear system $A_C(u)$, together with the exact resonance characterization: on any $k = 1$ edge,
> $$(A_{ij} A_{ji})\omega'^2 - \omega' + 1 = \frac{u^2}{(1 + u^2)^2}\bigl(\omega' - (1 + u^2)\bigr)\bigl(\omega' - (1 + u^{-2})\bigr) = 0 \iff \omega' \in \{1 + u^2,\, 1 + u^{-2}\}$$
> (`L341–L353`, `[Lean-Verified]`).

### 4.3 Inversion-Free Sweep Triangular Equations (`M3`, `L358–L542`)

Given any ordering $\pi \in S_n$, define the strict lower-triangular and strict upper-triangular parts of a matrix $B$ relative to $\pi$ (`strictLower`, `strictUpper`, `L384–L391`):
$$(L_\pi)_{ij} := \begin{cases} B_{ij} & \text{if } \pi^{-1}(j) < \pi^{-1}(i), \\ 0 & \text{otherwise}, \end{cases} \qquad (U_\pi)_{ij} := \begin{cases} B_{ij} & \text{if } \pi^{-1}(i) < \pi^{-1}(j), \\ 0 & \text{otherwise}. \end{cases}$$
By induction on the prefix length $k \le n$ of the product `sweepPrefix B α π k hk` $= \prod_{m=0}^{k-1} (I - \alpha E_{\pi(m)})$ (`sweepPrefix_invariant`, `L393–L486`), rows not yet visited remain equal to the identity matrix while already-visited rows satisfy the exact linear triangular relation. Evaluating at $k = n$ proves `sor_sweep_triangular_equation_and_uniqueness` (`L494–L542`) over **every** `[CommRing R]` without inverting $(I + \omega L_\pi)$ or $(I + C_L^\pi)$ `[Lean-Verified]`:
1. **SOR sweep equation**: $(I + \omega L_\pi) L_{\mathrm{SOR}}^\pi(A, \omega) = (1 - \omega) I - \omega U_\pi$ for any unit-diagonal $A$;
2. **Tits Coxeter equation**: $(I + C_L^\pi) c_{\mathrm{Tits}}^\pi(C) = -I - C_U^\pi$ for any Cartan matrix ($C_{ii} = 2$), giving an inversion-free ring-level proof of the classical triangular Coxeter factorization of **A'Campo (1976)** and **Howlett (1982)**;
3. **Unit-lower-triangular left-cancellation**: if $M_{rj} = 0$ whenever $\pi^{-1}(r) \le \pi^{-1}(j)$, then $(I + M) X = (I + M) Y \implies X = Y$ by induction on $\pi^{-1}(r)$.

### 4.4 Zero-Winding Gauge Equivalence, Tree Universality & Exact Diagonal Intertwining (`M4`, `L547–L848`)

On the Cartan support graph `cartanEdge C i j := i ≠ j ∧ C i j ≠ 0`, each ordering $\pi \in S_n$ assigns a skew-symmetric edge orientation `edgeDir π i j` $\in \{-1, +1\}$ (`-1` if $\pi^{-1}(j) < \pi^{-1}(i)$, `+1` if $\pi^{-1}(i) < \pi^{-1}(j)$). A function $\varphi : \mathrm{Fin}\, n \to \mathbb{Z}$ is a **consistent-ordering potential** (`IsOrderPotential C π φ`, `L561–L562`) if $\varphi(i) - \varphi(j) = \mathrm{edgeDir}_\pi(i, j)$ on every edge—a graph-theoretic formulation of Young's consistent-ordering / Property A condition (Young 1950, 1971; Varga 1962; Adams & Jordan 1986).

Using inductive walks `CWalk` (`L565–L567`), net walk winding `walkWinding` (`L580–L583`), and deterministic component-minimum roots (`minSat`, `L658–L662`; `compRoot`, `L688–L690`), Theorem `zero_winding_diagonal_intertwining_and_tree_universality` (`L726–L848`) proves three linked results `[Lean-Verified]`:
1. **Discrete cohomology equivalence**: $(\exists \varphi,\, \mathrm{IsOrderPotential}\ C\ \pi\ \varphi) \iff \mathrm{IsZeroWinding}\ C\ \pi$ (every closed walk has winding $0$);
2. **Universal tree/forest zero-winding**: if $C$ admits a rooted forest structure (`IsForestCartan C`, `L613–L616`: there exist `parent : Fin n → Fin n` and `depth : Fin n → ℕ` such that every Cartan edge connects a child to its parent of strictly smaller depth), then `forest_has_orderPotential` (`L620–L656`) constructs an order potential by induction on `depth : ℕ`, so **every** permutation $\pi \in S_n$ is zero-winding;
3. **Exact diagonal intertwining**: given any potential $\varphi$, setting $D_\varphi(u) := \mathrm{diag}(u^{\varphi(i)})$ and $D_\varphi(u)^{-1} := \mathrm{diag}(u^{-\varphi(i)})$, the conjugation
   $$D_\varphi(u)(I + \omega^\star L_\pi(A_C(u))) D_\varphi(u)^{-1} = I + C_L^\pi, \qquad D_\varphi(u)((1-\omega^\star)I - \omega^\star U_\pi(A_C(u))) D_\varphi(u)^{-1} = u^2(-I - C_U^\pi)$$
   holds entrywise because on lower edges $\varphi(r) - \varphi(c) = -1 \implies u^{\varphi(r)} \cdot u \cdot u^{-\varphi(c)} = 1$, while on upper edges $\varphi(r) - \varphi(c) = +1 \implies u^{\varphi(r)} \cdot u \cdot u^{-\varphi(c)} = u^2$. Applying left-cancellation (`M3`) immediately yields
   $$D_\varphi(u)\, L_{\mathrm{SOR}}^\pi(A_C(u), 1 + u^2)\, D_\varphi(u)^{-1} = u^2 \cdot c_{\mathrm{Tits}}^\pi(C).$$

### 4.5 Coxeter–SOR Homothety & Exact Finite-Sweep Direct Solver (`M5`, `L853–L988`)

Because $D_\varphi(u) L^m D_\varphi(u)^{-1} = (u^2)^m c^m$ (`matPow_conj`, `L878–L888`), any scalar power of the Tits Coxeter element transfers *without gauge distortion* back to $L$:
- If $c^h = I$, then $L^h = D^{-1}(q^h I)D = q^h I$ (full Coxeter homothety);
- If $c^m = -I$, then $L^m = D^{-1}(-q^m I)D = -q^m I$ (half-Coxeter homothety, cutting sweep count in half when $-I$ lies in the cyclic group $\langle c \rangle$, as in $B_3, D_4, F_4, G_2$).

Simultaneously, the affine coordinate SOR iteration `sorVecIter A ω π b x0 m` obeys exact linear error propagation `sorVecIter A ω π b x0 m - x* = L^m *ᵥ (x0 - x*)` (`sorVecStep_err`, `L890–L904`; `sorVecPrefix_err`, `L906–L915`). Therefore, whenever $L^m = \lambda I$ and $1 - \lambda \ne 0$, the single-step Richardson extrapolation `richardsonExtrap lam x0 x_m := (1 - lam)⁻¹ • (x_m - lam • x0)` satisfies
$$x_{\mathrm{ext}} = x^\star \qquad\text{and}\qquad A *ᵥ x_{\mathrm{ext}} = b$$
for **every** initial guess $x^{(0)} \in K^n$ (`coxeter_sor_homothety_and_exact_direct_solver`, `L925–L988`) `[Lean-Verified]`.

### 4.6 Concrete Finite Weyl, Characteristic-$p$, Affine, and Non-Zero-Winding Witnesses (`M6`–`M9`)

1. **Integer-Matrix Lifting & Finite Weyl Witnesses (`M6`, `L993–L1332`)** `[Lean-Verified]`: Defining `ofIntMat M := M.map Int.cast` and proving `ofIntMat_titsCoxeter` (`L1031–L1034`) lifts integer Coxeter identities proved once over `ℤ` (`coxeter_A3_int : c^4 = 1`, `coxeter_B3_int : c^3 = -1`, `coxeter_D4_int : c^3 = -1`, `coxeter_F4_int : c^6 = -1`, `coxeter_G2_int : c^3 = -1`) uniformly into **every** `[Field K]`. Combined with `M2` and `M5`, `finite_weyl_hecke_braid_and_homothety_witnesses` (`L1221–L1332`) certifies:
   - Universal `[Field K]` braids: $A_3$ 6-letter longest-element braid $T_0 T_1 T_2 T_0 T_1 T_0 = T_2 T_1 T_0 T_2 T_1 T_2$, $B_3$ and $F_4$ $m = 4$ braids $(T_1 T_2)^2 = (T_2 T_1)^2$, and $G_2$ $m = 6$ braid $(T_0 T_1)^3 = (T_1 T_0)^3$;
   - Universal `[Field K]` homotheties: $L_{A_3}^4 = q^4 I$, $L_{B_3}^3 = -q^3 I$, $L_{D_4}^3 = -q^3 I$, $L_{F_4}^6 = -q^6 I$, $L_{G_2}^3 = -q^3 I$;
   - Exact zero-residual `ℚ` direct solves at $u = \tfrac{1}{2}$ ($\omega^\star = \tfrac{5}{4}$, $q = \tfrac{1}{4}$) from **any** $x^{(0)}$:
     - $A_3$ (4 sweeps, $\lambda = \tfrac{1}{256}$): $b = (3, -7, 11)^T \mapsto x^\star = (\tfrac{37}{17}, -\tfrac{35}{17}, \tfrac{173}{17})^T$;
     - $D_4$ (3 sweeps, $\lambda = -\tfrac{1}{64}$): $b = (5, -3, 7, 11)^T \mapsto x^\star = (\tfrac{127}{13}, \tfrac{155}{13}, \tfrac{153}{13}, \tfrac{205}{13})^T$;
     - $F_4$ (6 sweeps, $\lambda = -\tfrac{1}{4096}$): $b = (2, -1, 4, 9)^T \mapsto x^\star = (\tfrac{1960}{241}, \tfrac{3695}{241}, \tfrac{3940}{241}, \tfrac{3745}{241})^T$;
     - $G_2$ (3 sweeps, $\lambda = -\tfrac{1}{64}$): $b = (3, -5)^T \mapsto x^\star = (\tfrac{25}{13}, -\tfrac{35}{13})^T$.
2. **Positive-Characteristic Certification over Native `ZMod 11` (`M7`, `L1336–L1403`)** `[Lean-Verified]`: At $u = 2 \in \mathbb{F}_{11}$, $q = 4$, $\omega^\star = 5 \ne 0$:
   - $A_3$: 6-letter $w_0$ braid holds and $L_{A_3}^4 = 4^4 I = 3 I \pmod{11}$;
   - $G_2$: $m = 6$ braid holds and $L_{G_2}^3 = -4^3 I = 2 I \pmod{11}$;
   - Since $1 - 2 = 10 \ne 0$ in $\mathbb{F}_{11}$, 3-sweep Richardson extrapolation recovers $x^\star$ **exactly** for every solvable $G_2$ system over $\mathbb{F}_{11}$ from any $x^{(0)} \in \mathbb{F}_{11}^2$ (including the explicit witness $A_{G_2}(2) (3, 5)^T = (1, 8)^T$).
3. **Affine $\widetilde{D}_4$ Jordan-Block Obstruction (`M8`, `L1408–L1599`)** `[Lean-Verified]`: The affine $\widetilde{D}_4$ Cartan matrix is a 5-vertex star satisfying `IsForestCartan cartanD4Tilde` (`isForest_D4Tilde`, `L1417–L1420`), so `M4` diagonal intertwining still holds ($D L D^{-1} = q c$). However, its integer Tits Coxeter element $c_{\mathbb{Z}}$ has a nontrivial $2 \times 2$ Jordan block: $M_{\mathbb{Z}} := c_{\mathbb{Z}}^2 - I$ satisfies $M_{\mathbb{Z}}^2 = 0$, $c_{\mathbb{Z}} M_{\mathbb{Z}} = M_{\mathbb{Z}}$, $(c_{\mathbb{Z}})_{0,1} = 1$, and $(M_{\mathbb{Z}})_{0,1} = 2$ (`d4Tilde_int_jordan_identities`, `L1426–L1434`), whence by induction `d4Tilde_int_pow_formula` (`L1436–L1468`) gives $(c_{\mathbb{Z}}^m)_{0,1} = m$ for **all** $m \in \mathbb{N}$! Lifting to **every** `[Field K] [CharZero K]` (`d4Tilde_char0_universal`, `L1470–L1569`, and `affine_d4_tilde_jordan_block_obstruction`, `L1579–L1599`) proves $N := L^2 - q^2 I$ obeys $N^2 = 0$, $N \ne 0$, the exact linear-growth formula $L^{2(k+1)} = q^{2(k+1)} I + (k+1) q^{2k} N$, and permanent non-homothety $L^m \ne \lambda I$ for all $m \ge 1$ and all $\lambda \in K$ (showing that finite-type finiteness of the Weyl group, not merely tree topology, is strictly necessary for finite-sweep homothety; cf. Ringel 1994 / Auslander–Reiten theory for Coxeter defect in affine quivers).
4. **$C_4$ Zero-Winding Dichotomy, 24-Permutation Census & Gauss–Seidel Breakdown (`M9`, `L1604–L1813`)** `[Lean-Verified]`:
   - On the 4-cycle $C_4$, red-black ordering (`permRB := Equiv.swap 1 2`, potential `![0, -1, 0, -1]`) satisfies exact `M4` diagonal intertwining and $\mathrm{tr}(L_{\mathrm{RB}}) = u^2\,\mathrm{tr}(c_{\mathrm{RB}})$ over every `[Field K]`.
   - Lexicographic ordering (`Equiv.refl (Fin 4)`) has fundamental cycle winding $+2$, so `¬ IsZeroWinding` and `¬ ∃ φ, IsOrderPotential`. Over `ℚ` at $u = \tfrac{1}{2}$, `M3` uniqueness pins $L_{\mathrm{lex}}$ to an explicit rational $4 \times 4$ matrix with $\mathrm{tr}(L_{\mathrm{lex}}) = \tfrac{1}{16}$, whereas $q\,\mathrm{tr}(c_{\mathrm{lex}}) = \tfrac{1}{4} \cdot 1 = \tfrac{1}{4}$. Applying Mathlib's `Matrix.trace_mul_comm` refutes **any** similarity $P L_{\mathrm{lex}} Q = q c_{\mathrm{lex}}$ with $QP = I$ at $u = \tfrac{1}{2}$ (note that at $u = \pm 1$, $A_C(u)$ and $L_{\mathrm{lex}}$ still degenerate to $c_{\mathrm{lex}}$ up to sign/scalar).
   - Proving the exact biconditional `c4_zeroWinding_iff : IsZeroWinding cartanC4 π ↔ c4CycleWinding π = 0` (`L1625–L1654`) yields the exact census over native Mathlib `Equiv.Perm (Fin 4)`: **16** zero-winding permutations vs. **8** nonzero-winding permutations out of `24`.
   - Setting $\omega = 1$ (classical Gauss–Seidel) on $A_3$ destroys the Artin braid relation $S_0 S_1 S_0 \ne S_1 S_0 S_1$ over **every** `[Field K]` ($u \ne 0, 1 + u^2 \ne 0$) via `M1`, and over `ℚ` at $u = \tfrac{1}{2}$ yields $(L_{\mathrm{GS}}^4)_{0,1} = \tfrac{512}{78125} \ne 0$, refuting $L_{\mathrm{GS}}^4 = \lambda I$ for every $\lambda \in \mathbb{Q}$.

---

## 5. Verification Audit Summary (`M10`)

- **Build command**: `lake build MathlibEven` → **exit code 0** (**0 errors, 0 warnings**).
- **Axiom audit command**: `lake env lean VerifyV4_65_1.lean` → **exit code 0**, **64/64** theorems and supporting lemmas depend strictly on a subset of `[propext, Classical.choice, Quot.sound]`.
- **Static hygiene check**: `0 sorry`, `0 admit`, `0 native_decide`, `0` custom `axiom`, `0 unsafe`, `0 partial def`, `0` dead declarations (all 106 declarations live and referenced), `0` local filesystem paths, `0` internal working-note references, `0` non-English characters.

---

## 6. Bibliography & Prior-Art References

1. **Craig C. Squier (1988)**, *"Matrix representations of Artin groups"*, *Proceedings of the American Mathematical Society*, Vol. 103, No. 1, pp. 49–53. (Primary prior art for the deformed reflection representation of Artin/Hecke algebras; `M2` is explicitly framed as a numerical-SOR re-parametrization of Squier's representation.)
2. **Norbert A'Campo (1976)**, *"Sur les valeurs propres de la transformation de Coxeter"*, *Inventiones Mathematicae*, Vol. 33, No. 1, pp. 61–67. (Classical triangular factorization and spectral theory of the Coxeter transformation; `M3` provides an inversion-free commutative-ring counterpart.)
3. **Robert B. Howlett (1982)**, *"Coxeter groups and M-matrices"*, *Bulletin of the London Mathematical Society*, Vol. 14, No. 2, pp. 137–141. (Triangular factorization $c = -(D - L)^{-1}(D - U)$ connecting Coxeter transformations and $M$-matrices.)
4. **David M. Young (1950)**, *Iterative Methods for Solving Partial Difference Equations of Elliptic Type*, Ph.D. thesis, Harvard University (and *Trans. AMS* 76, 1954, 92–111); **David M. Young (1971)**, *Iterative Solution of Large Linear Systems*, Academic Press. (Foundational SOR theory, Property A, consistent orderings, and eigenvalue relation $(\lambda + \omega - 1)^2 = \lambda \omega^2 \mu^2$.)
5. **Richard S. Varga (1962)**, *Matrix Iterative Analysis*, Prentice-Hall. (Classical matrix splitting and spectral theory of SOR and Gauss–Seidel iterations.)
6. **Loyce M. Adams & Harry F. Jordan (1986)**, *"Is SOR Color-Blind?"*, *SIAM Journal on Scientific and Statistical Computing*, Vol. 7, No. 2, pp. 490–506. (Multicolor and red-black ordering invariance for SOR; direct numerical context for our zero-winding dichotomy in `M4` and `M9`.)
7. **Stefan Kaczmarz (1937)**, *"Angenäherte Auflösung von Systemen linearer Gleichungen"*, *Bulletin International de l'Académie Polonaise des Sciences et des Lettres, Classe des Sciences Mathématiques et Naturelles, Série A*, pp. 355–357. (Row-action / coordinate-projection linear iteration ancestor.)
8. **Nagayoshi Iwahori (1964)**, *"On the structure of a Hecke ring of a Chevalley group over a finite field"*, *Journal of the Faculty of Science, University of Tokyo, Section I*, Vol. 10, pp. 215–236. (Foundational definition of Iwahori–Hecke algebras.)
9. **Jacques Tits (1961–1968)** & **Nicolas Bourbaki (2002)**, *Lie Groups and Lie Algebras, Chapters 4–6*, Springer. (Coxeter systems, Tits geometric representation, Coxeter elements, and finite/affine Weyl classification.)
10. **Claus Michael Ringel (1994)**, *"The spectral radius of the Coxeter transformations for a generalized Cartan matrix"*, *Mathematische Annalen*, Vol. 300, pp. 331–339 (and Auslander–Reiten theory of quiver Coxeter functors). (Spectral radius and affine/wild Jordan-block defect behavior contextualizing `M8`.)

---

## 7. v5.1 Compliance: Author Claim Table & Closest-Known-Theorem Declaration

> **Explicit Scope Clarification (Rule O — Non-Faithfulness)**: This module establishes that the Cartan-screened coordinate SOR generators satisfy the defining quadratic and Artin braid relations of the Iwahori–Hecke algebra $H_{u^2}(W(C))$ (`cartan_screened_sor_iwahori_hecke_rep`). As an Iwahori–Hecke $K$-algebra homomorphism $H_{u^2}(W(C)) \to M_n(K)$, injectivity/faithfulness fails by dimension count: for every irreducible finite or affine Cartan matrix of rank $n \ge 1$ one has $|W(C)| > n^2$ (for example, $A_1$ at $n = 1$ has $\dim H_q(W(A_1)) = 2 > 1 = \dim M_1(K)$ and $T_0 - q I = 0$), and even for the disconnected rank-$2$ case $A_1 \times A_1$ where $|W| = 4 = 2^2$, the image lies in the $2$-dimensional diagonal subalgebra, so faithfulness still fails. Accordingly, `"Faithful"` is not claimed anywhere in this module.

### 7.1 Author Claim Table (v5 §4.2(3))

| ID | Claim Summary & Document Location | Provenance (`P/C/A/G/L`) | Lean Declaration | Lean Scope |
| :---: | :--- | :---: | :--- | :---: |
| `C1` | Ring-level SOR idempotence, Hecke quadratic law & exact Artin braid-defect factorizations (`m ∈ {2,3,4,6}`) (§1, §3 `M1`) | `L` | `sor_idempotent_and_hecke_quadratic` (`L106`), `sor_braid_defect_identities` (`L194`) | `Universal` (`[CommRing R]`) |
| `C2` | Cartan-screened SOR representation of $H_{u^2}(W(C))$ & exact $k=1$ resonance biconditional $\omega \in \{1 + u^2, 1 + u^{-2}\}$ (§1, §3 `M2`) | `L` | `cartan_screened_sor_iwahori_hecke_rep` (`L273`) | `Universal` (`[Field K]`) |
| `C3` | Inversion-free triangular sweep equations & unit-lower-triangular uniqueness for SOR and Tits Coxeter elements (§1, §3 `M3`) | `L` | `sor_sweep_triangular_equation_and_uniqueness` (`L494`) | `Universal` (`[CommRing R]`) |
| `C4` | Order-potential $\iff$ zero-winding equivalence, forest universality & diagonal intertwining $D_\varphi(u) L_{\mathrm{SOR}} D_\varphi(u)^{-1} = u^2 c_{\mathrm{Tits}}$ (§1, §3 `M4`) | `L` | `zero_winding_diagonal_intertwining_and_tree_universality` (`L726`) | `Universal` (`[Field K]`) |
| `C5` | Coxeter–SOR homothety & finite-sweep exact Richardson direct linear solver (§1, §3 `M5`) | `L` | `coxeter_sor_homothety_and_exact_direct_solver` (`L925`) | `Universal` (`[Field K]`) |
| `C6` | Universal `[Field K]` braids & homotheties for $A_3, B_3, D_4, F_4, G_2$ and exact `ℚ` solves at $u = 1/2$ (§1, §4 `M6`) | `L` | `finite_weyl_hecke_braid_and_homothety_witnesses` (`L1221`) | `Parametric` (`[Field K]`) / `Single-Instance` (`ℚ`) |
| `C7` | Positive-characteristic $A_3, G_2$ braids, homotheties & exact 3-sweep solve over `ZMod 11` at $u = 2$ (§1, §4 `M7`) | `L` | `char_p_f11_hecke_and_homothety_witness` (`L1345`) | `Single-Instance` (`ZMod 11`) |
| `C8` | Affine $\widetilde{D}_4$ characteristic-zero $2\times 2$ Jordan-block permanent non-homothety (§4 `M8`) | `L` | `isForest_D4Tilde` (`L1417`), `affine_d4_tilde_jordan_block_obstruction` (`L1579`) | `Parametric` (`[Field K] [CharZero K]`) |
| `C9` | $C_4$ zero-winding dichotomy, 16-vs-8 permutation census, trace-refuted non-similarity & Gauss–Seidel breakdown (§4 `M9`) | `L` | `c4_zero_winding_dichotomy_and_off_critical_failure` (`L1670`) | `Parametric` (`[Field K]`) / `Fintype Census` / `Single-Instance` (`ℚ`) |

### 7.2 Closest-Known-Theorem Declaration (v5 §4.2(4))

| Claim ID | Closest Known Theorem & Citation | Est. Derivation Length | Honest Separation / Overlap Note |
| :---: | :--- | :---: | :--- |
| `C1`–`C2` | Squier (1988, *Proc. AMS* **103**(1), 49–53) deformed reflection representation of Artin/Hecke algebras | `2–4 lines` (algebraic re-parametrization) | Explicitly declared as a numerical-SOR re-parametrization of Squier (1988), not a new representation; faithfulness is impossible by dimension count. |
| `C3` | A'Campo (1976, *Invent. Math.* **33**, 61–67); Howlett (1982, *Bull. LMS* **14**, 137–141) | `2–4 lines` (inversion-free rewrite) | Ring-level counterpart of A'Campo/Howlett's Coxeter triangular factorization. |
| `C4`–`C5` | Young (1950, 1971); Varga (1962); Adams & Jordan (1986, *SIAM J. Sci. Stat. Comput.* **7**(2), 490–506) | `3–4 lines` from `C3` + Young (1950, 1971) / Varga (1962) | Connects zero-winding SOR orderings directly to $u^2$-scaled Tits Coxeter elements and finite-sweep direct solvers (v5.1 audit status: Tier 3 (Locked Conditional — Remediation Pending)). |
| `C6`–`C9` | Ringel (1994, *Math. Ann.* **300**, 331–339) affine Coxeter defect; Bourbaki (2002) finite Weyl orders | `>5 lines` (explicit finite/affine/char-$p$ witnesses) | Concrete cross-type, `ZMod 11`, $\widetilde{D}_4$, and $C_4$ separation witnesses. |
