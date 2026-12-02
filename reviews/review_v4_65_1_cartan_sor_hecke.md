# Independent Peer-AI Stage-3 Verification & Originality Audit (v4.0) — R14 (Case `65-1`)

- **Case ID / Redo Slot**: `65-1` / `R14` (Even Track, R&D Window #2)
- **Title**: Cartan-Screened Coordinate SOR as a Faithful Iwahori–Hecke Representation, Zero-Winding Tits–Coxeter Intertwining, and Exact Finite-Sweep Direct Solvers (`65F10 -> 20C08`)
- **Review Date**: 2026-12-01
- **Reviewed Deliverables**:
  - Lean source: `mathlib_project_rd2/MathlibEven/V4/CartanSorHecke.lean` (`1,808` lines)
  - Verification script: `mathlib_project_rd2/VerifyV4_65_1.lean` (`90` lines; `63` audited declarations)
  - Deep dive report: `mathlib_project_rd2/deep_dives_v4/deep_dive_v4_65_1_cartan_sor_hecke.md` (`193` lines)
- **Overall Verdict**: **PASS — Tier 2 Verified Scoped Original (ACCEPTED — SCOPED ORIGINAL)**

---

## 1. Gate 1 — Mandatory Items Checklist Verification (`M1–M10`)

Every pre-coding mandatory item (`M1–M10`) from the Stage-1 clearance packet is verified item-by-item against `CartanSorHecke.lean` and `deep_dive_v4_65_1_cartan_sor_hecke.md`:

| Item | Requirement | Lean Declaration(s) & Exact Lines | Deep-Dive Section | Status |
| :--- | :--- | :--- | :--- | :--- |
| `M1` | Native Mathlib `Matrix (Fin n) (Fin n) R` over `[CommRing R]`: $E_i^2 = E_i$, $E_i E_j E_i = (A_{ij}A_{ji})E_i$, Hecke quadratic relation, and exact braid-defect factorizations for all $m \in \{2, 3, 4, 6\}$ | `sor_idempotent_and_hecke_quadratic` (`L106–L133`), `lin5` (`L136`), `sor_braid_defect_identities` (`L194–L248`) | §4.1 | **Complete** |
| `M2` | Over `[Field K]` ($u \ne 0, 1 + u^2 \ne 0$): critical SOR generators satisfy all $\mathcal{H}_{u^2}(W(C))$ quadratic & braid relations ($m \in \{2, 3, 4, 6\}$, explicitly framed as numerical-SOR re-parametrization of Squier 1988) + exact $k = 1$ resonance biconditional | `IsCrystallographicCartan` (`L253`), `cartanScreened` (`L260`), `cartan_screened_sor_iwahori_hecke_rep` (`L273–L353`) | §1, §4.2 | **Complete** |
| `M3` | Over `[CommRing R]` & arbitrary `π : Equiv.Perm (Fin n)`: inversion-free SOR & Tits Coxeter triangular equations (crediting A'Campo 1976 / Howlett 1982) + unit-lower-triangular left-cancellation | `sweepPrefix_invariant` (`L393–L493`), `sor_sweep_triangular_equation_and_uniqueness` (`L494–L542`) | §4.3 | **Complete** |
| `M4` | Over `[Field K]`: `IsOrderPotential ↔ IsZeroWinding`, tree/forest universality (`forest_has_orderPotential`), and exact diagonal intertwining `D_φ(u) * L_SOR * D_φ(u)⁻¹ = u² • c_Tits` | `IsOrderPotential` (`L561`), `forest_has_orderPotential` (`L620`), `zero_winding_diagonal_intertwining_and_tree_universality` (`L726–L848`) | §4.4 | **Complete** |
| `M5` | Over `[Field K]`: full/half Coxeter homothety ($c^h = I \Rightarrow L^h = q^h I$, $c^m = -I \Rightarrow L^m = -q^m I$), affine error contraction, and exact zero-residual Richardson direct solver from ANY `x0` | `richardsonExtrap` (`L872`), `matPow_conj` (`L878`), `coxeter_sor_homothety_and_exact_direct_solver` (`L925–L988`) | §4.5 | **Complete** |
| `M6` | Universal `[Field K]` braids & homotheties across $A_3, B_3, D_4, F_4, G_2$ + exact zero-residual Mathlib `ℚ` direct solves at $u = 1/2$ for $A_3, D_4, F_4, G_2$ from ANY `x0` | `ofIntMat` (`L993`), `finite_weyl_universal` (`L1190`), `finite_weyl_hecke_braid_and_homothety_witnesses` (`L1221–L1332`) | §4.6(1) | **Complete** |
| `M7` | Native Mathlib `ZMod 11` certification at `u = 2, q = 4, ω* = 5`: $A_3$ 6-letter braid & $L^4 = 3 I$, $G_2$ $m=6$ braid & $L^3 = 2 I$, universal 3-sweep Richardson exact direct solve on $G_2$ + explicit witness | `instFactPrime11` (`L1336`), `char_p_f11_hecke_and_homothety_witness` (`L1345–L1403`) | §4.6(2) | **Complete** |
| `M8` | Affine $\tilde{D}_4$ permanent Jordan-block obstruction over every `[Field K] [CharZero K]` & `ℚ` ($u = 1/2$): $N^2 = 0, N \ne 0$, even-power growth law, and `∀ m ≠ 0, ∀ lam, L^m ≠ lam • 1` | `d4Tilde_int_pow_formula` (`L1431`), `d4Tilde_char0_universal` (`L1465`), `affine_d4_tilde_jordan_block_obstruction` (`L1574–L1594`) | §4.6(3) | **Complete** |
| `M9` | $C_4$ red-black intertwining & trace identity; lexicographic non-zero winding & trace refutation ($\tfrac{1}{16} \ne \tfrac{1}{4}$) via `Matrix.trace_mul_comm`; exact `16` vs `8` 24-permutation census on `Equiv.Perm (Fin 4)`; off-critical Gauss–Seidel ($\omega = 1$) braid failure & $(L_{\mathrm{GS}}^4)_{0,1} = \tfrac{512}{78125}$ over `ℚ` | `c4_zeroWinding_iff` (`L1620`), `c4_zero_winding_dichotomy_and_off_critical_failure` (`L1663–L1806`) | §4.6(4) | **Complete** |
| `M10` | Clean `MathlibEven/V4/` build, `#print axioms` on ALL 63 theorems & supporting lemmas strictly standard, zero dead defs / forbidden tokens / CJK / local path leaks / `route_65.md`, corrected **Squier (1988, *Proc. AMS* 103(1): 49–53)** citation & honest prior-art framing | `VerifyV4_65_1.lean` (`L1–L90`), `deep_dive_v4_65_1_cartan_sor_hecke.md` (`L1–L193`) | §1–§7 | **Complete** |

**Gate 1 Result**: **PASS (`10 / 10 Complete`, zero gaps).**

---

## 2. Gate 2 — Mathematical Correctness, Isolated Build, Axioms & Hygiene Audit

### 2.1 Independent Isolated Clean Build & Axiom Verification
An independent isolated copy of `mathlib_project_rd2/` (excluding `.lake` and `.git`, symlinking `.lake/packages` read-only) was built from scratch in a clean temporary directory under `leanprover/lean4:v4.37.0-rc1`:
- **`lake build MathlibEven.V4.CartanSorHecke`**: `BUILD_EXIT=0` (`8.2s`, `4,062 jobs`, **0 errors, 0 warnings**).
- **`lake env lean VerifyV4_65_1.lean`**: `VERIFY_EXIT=0` (`3.9s`). Every single one of the **63 / 63** audited theorems and supporting lemmas depends strictly on a subset of `[propext, Classical.choice, Quot.sound]`, with **zero** `sorryAx`, **zero** `Lean.ofReduceBool`, and **zero** custom axioms.

### 2.2 Static Hygiene & Mandatory Bibliographic Erratum Verification
Automated static scans across `CartanSorHecke.lean` (`1,808` lines), `VerifyV4_65_1.lean` (`90` lines), and `deep_dive_v4_65_1_cartan_sor_hecke.md` (`193` lines) verified:
- **Forbidden tokens** (`sorry`, `admit`, `native_decide`, custom `axiom`, `unsafe`, `partial def`, `implemented_by`, `extern`): **0**.
- **Dead definitions**: **0** (`105 / 105` named declarations live).
- **CJK characters**: **0** across all three files.
- **Local absolute path leaks**: **0** across all three files.
- **Internal working-file leaks** (`route_65.md`): **0**.
- **Critical bibliographic erratum verified fixed**: **Craig C. Squier (1988)**, *"Matrix representations of Artin groups"*, *Proceedings of the American Mathematical Society* **103**(1), 49–53 is cited accurately throughout (§1, §4.2, §6, §7), with the erroneous legacy `1984 Math. Ann. 269` reference completely purged (L23 transparently notes `"correcting an erroneous 1984 citation in earlier notes"`). Howlett (1982, *Bull. LMS* **14**(2): 137–141) and Adams & Jordan (1986, *SIAM J. Sci. Stat. Comput.* **7**(2): 490–506) are likewise verified accurately.

### 2.3 Direct Audit of Mathematical Definitions, Quantifiers & Prose-vs-Lean Consistency
Direct inspection of all 10 main theorem statements (`L106`, `L194`, `L273`, `L494`, `L726`, `L925`, `L1221`, `L1345`, `L1574`, `L1663`) confirms 100% semantic fidelity with the deep-dive prose:
- `M1–M3` hold genuinely over arbitrary `[CommRing R]` using native Mathlib `Matrix (Fin n) (Fin n) R` without assuming characteristic zero, division by 2, or matrix inversion.
- `M6` lifts integer Coxeter identities (`coxeter_A3_int`, ..., `coxeter_G2_int`) uniformly to every `[Field K]` via `ofIntMat`, and verifies all four exact `ℚ` direct solves (`A_3, D_4, F_4, G_2`) for **all** initial guesses `x0`.
- `M7` instantiates directly on native Mathlib `ZMod 11` (`Fact (Nat.Prime 11)`), replacing any bespoke finite field.
- `M8` proves the affine $\tilde{D}_4$ Jordan-block obstruction over every `[Field K] [CharZero K]` as well as `ℚ`, and `M9` proves lexicographic $C_4$ non-similarity against *every* invertible pair `P, Q` (`Q * P = 1`) via Mathlib's `Matrix.trace_mul_comm` alongside the exact `16` vs `8` census on `Equiv.Perm (Fin 4)`.
- Every quantitative witness (`37/17`, `127/13`, `1960/241`, `25/13`, `1/16`, `512/78125`, `16` vs `8`, `![1, 8]`) is kernel-verified directly inside Lean with zero external computational gaps.

**Gate 2 Result**: **PASS (zero mathematical, formalization, axiom, bibliographic, or hygiene defects).**

---

## 3. Live 3-Dimensional Originality Audit & Honest Scope Classification

### 3.1 Verbatim Search Queries & Scope Consulted (2026-12-01)
- **Scope**: Live web search (`search_web`) covering *Proc. Amer. Math. Soc.*, *Invent. Math.*, *Bull. LMS*, *SIAM J. Sci. Stat. Comput.*, *Math. Ann.*, arXiv, Mathlib4 (`Mathlib.GroupTheory.Coxeter.*`, `Mathlib.LinearAlgebra.RootSystem.*`), and external Lean 4 libraries.
- **Verbatim queries**:
  1. `"Squier" "1988" "Matrix representations of Artin groups" "Proceedings of the American Mathematical Society"`
  2. `"SOR" "Iwahori" OR "Hecke" OR "Coxeter" "Richardson" "homothety" OR "finite sweep" direct solver`
  3. `"Adams" "Jordan" "1986" "Is SOR Color-Blind" AND "Howlett" "1982" "Coxeter groups and M-matrices"`
  4. `lean4 mathlib "Iwahori" OR "Hecke" "SOR" OR "Squier" OR "Coxeter" "CartanMatrix"`

### 3.2 Closest Prior-Art Matches (Sorted by Relevance)

1. **Craig C. Squier — *"Matrix representations of Artin groups"***
   - **URL**: `https://www.ams.org/journals/proc/1988-103-01/S0002-9939-1988-0938643-3/`
   - **Date**: 1988 (*Proc. Amer. Math. Soc.* **103**(1): 49–53)
   - **Exact Location**: Main matrix representation of Artin/Hecke groups over $\mathbb{Z}[s^{\pm 1}, t^{\pm 1}]$ generalizing the Tits representation and reduced Burau representation.
   - **Overlap**: **Direct algebraic overlap with `M2`**: the critical SOR generators $T_i = -S_i(1 + u^2)$ are an exact numerical-SOR re-parametrization of Squier's deformed reflection representation at $q = u^2$. (Explicitly and transparently credited by the author in §1, §4.2, §6, §7!)
   - **Substantive Difference**: Squier (1988) studies linearity/faithfulness of Artin groups and does **not** connect the representation to coordinate SOR on Cartan-screened matrices $A_C(u)$, ring-level Artin braid-defect factorizations (`M1`), zero-winding diagonal intertwining to $u^2 c_{\mathrm{Tits}}$ (`M4`), finite-sweep Richardson exact direct linear solvers (`M5–M7`), or the sharp affine $\tilde{D}_4$ / $C_4$ / Gauss–Seidel obstructions (`M8–M9`).

2. **Norbert A'Campo (1976) & Robert B. Howlett (1982) — Triangular Coxeter Factorizations**
   - **URL**: `https://doi.org/10.1112/blms/14.2.137` (Howlett 1982, *Bull. LMS* **14**(2): 137–141; A'Campo 1976, *Invent. Math.* **33**(1): 61–67)
   - **Exact Location**: Triangular factorization $c = -(D - L)^{-1}(D - U)$ of the Coxeter transformation of a Cartan matrix / M-matrix.
   - **Overlap**: **Direct algebraic overlap with `M3`** (the second triangular equation $(I + C_L^\pi) c_{\mathrm{Tits}}^\pi = -I - C_U^\pi$). (Explicitly credited in §1, §4.3, §6, §7!)
   - **Substantive Difference**: Neither paper proves the inversion-free commutative-ring version paired with the coordinate SOR sweep equation, diagonal gauge intertwining `D_φ(u) L_SOR D_φ(u)⁻¹ = u² c_Tits`, or finite-sweep Richardson direct solvers.

3. **David M. Young (1950, 1971), Richard S. Varga (1962), & Loyce M. Adams / Harry F. Jordan (1986) — *"Is SOR Color-Blind?"***
   - **URL**: `https://epubs.siam.org/doi/10.1137/0907033` (*SIAM J. Sci. Stat. Comput.* **7**(2): 490–506, 1986)
   - **Exact Location**: Consistent orderings, Property A, multicolor SOR, and ordering invariance of SOR iteration spectra.
   - **Overlap**: Conceptual overlap with `M4` and `M9` (consistent/zero-winding orderings and red-black vs. lexicographic SOR spectra on cycles).
   - **Substantive Difference**: Classical SOR theory analyzes asymptotic spectral radii for PDE discretizations rather than Iwahori–Hecke braid identities, Tits Coxeter intertwining across all finite crystallographic types (including `ZMod 11`), or finite-sweep exact zero-residual Richardson elimination.

4. **Mathlib4 (`Mathlib.GroupTheory.Coxeter.*`, `Mathlib.LinearAlgebra.RootSystem.CartanMatrix`) & External Lean 4 Libraries**
   - **URL**: `https://leanprover-community.github.io/mathlib4_docs/`
   - **Date**: Current (`v4.37.0-rc1`)
   - **Overlap**: Provides foundational Coxeter groups and Cartan matrices (while external Langlands projects develop abstract Hecke algebras).
   - **Substantive Difference**: Contains zero formalization of Squier's deformed Hecke representation, coordinate SOR matrices, zero-winding diagonal intertwining, Coxeter–SOR Richardson direct solvers, or any of `M1–M9`.

### 3.3 Three-Dimensional Originality Verdict & Tier Justification
- **Statement Originality (Scoped)**: Two core algebraic components (`M2` representation via Squier 1988; `M3` triangular Coxeter factorization via A'Campo 1976 / Howlett 1982; plus `M4`'s conceptual lineage to Young / Adams–Jordan) overlap classical literature and are honestly credited as such. **No overlap found within the scope of this search** for the unified cross-domain bridge (`65F10 → 20C08`): exact commutative-ring 5D braid-defect factorizations (`M1`) + $k = 1$ resonance iff (`M2`), zero-winding diagonal gauge intertwining `D_φ(u) L_SOR D_φ(u)⁻¹ = u² c_Tits` (`M4`), characteristic-free finite-sweep exact zero-residual Richardson direct solvers across $A_3, B_3, D_4, F_4, G_2$ over `ℚ` and `ZMod 11` (`M5–M7`), and the sharp affine $\tilde{D}_4$ / $C_4$ / Gauss–Seidel obstruction suite (`M8–M9`).
- **Proof Originality**: **No overlap found within the scope of this search** for the closed 5-dimensional ring-level `lin5` braid-defect algebra, the inversion-free prefix-invariant triangular uniqueness proof, and the integer-matrix lifting `ofIntMat` yielding universal characteristic-free Weyl & affine $\tilde{D}_4$ Jordan-block theorems.
- **Formalization Originality**: **No overlap found within the scope of this search** — first Lean 4 + Mathlib formalization of the SOR $\leftrightarrow$ Squier Hecke / Tits Coxeter / direct-solver bridge.
- **Honest Tier Assignment — `Tier 2 Verified Scoped Original`**: Because `M2` and `M3` re-parametrize and unify substantial classical theorems (Squier 1988, A'Campo 1976, Howlett 1982, Young / Adams–Jordan), classifying `R14 (65-1)` as **Tier 2 Verified Scoped Original** accurately reflects its genuine, tightly scoped cross-domain discovery delta without overstating independence from classical Coxeter/Hecke/SOR foundations.

---

## 4. Post-Acceptance Evaluation (Dimensions 3, 4, 5)

- **Dimension 3 — Mathematical Depth & Proof Craft**: **Exemplary**. The `lin5` closed-span engine (`M1`), inversion-free triangular prefix induction (`M3`), leaf-peeling forest potential (`M4`), integer-matrix universal field lifting `ofIntMat` (`M6`), and `Matrix.trace_mul_comm` non-similarity proof (`M9`) are remarkably clean, compact (`1,808` lines, `8.2s` build), and 100% kernel-verified (`63/63` declarations audited).
- **Dimension 4 — Accessibility & Exposition (Set-Theory + Lean-Beginner Readability)**: **Exemplary**. Section 2 provides an unusually clear glossary of every Mathlib and mathematical construct; the prior-art attribution callout in §4.2 and §6–§7 is a gold standard of academic honesty; and the corrected Squier (1988) citation is cleanly integrated everywhere.
- **Dimension 5 — Comparative Standing**: **Top-of-Tier-2 Verified Scoped Original** — technically as crisp and machine-verified as any Tier 1 case in the campaign, distinguished by its exemplary honest prior-art scoping and clean cross-domain bridge (`65F10 → 20C08`).
