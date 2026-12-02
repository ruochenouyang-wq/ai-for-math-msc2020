# Independent Peer-AI Stage-3 Acceptance Review — Case `93-1` (`R19`, Odd Track)

- **Case ID / Title**: `93-1` (`R19`) — *Lattice Trichotomy and Finite-Field Möbius Laws of Controlled Invariant Subspaces*
- **MSC2020 Cross-Domain Bridge**: `93B27` (Geometric linear control theory, controlled invariant subspaces, and feedback pole placement) $\longrightarrow$ `06C10` (Semimodular, geometric, graded lattices, and finite-poset Möbius functions)
- **Authoring Track**: R&D Window #1 (`mathlib_project`, Odd Track)
- **Reviewed Artifacts**:
  - Formal Lean 4 + Mathlib module: `mathlib_project/MathlibProject/V4/ControlledInvariantLattice.lean` (`12,682` lines, `522` top-level declarations, 100% native Mathlib4 migration over `[Field K]`, `Submodule`, `Module.finrank`, `Polynomial K`, `Irreducible`, `[IsAlgClosed K]`, `Mathlib.Order.ModularLattice`, `IncidenceAlgebra.mu ℤ`, `[Fintype K]`, `ZMod 2`, `ZMod 3`, `ℚ`)
  - Standalone axiom audit harness: `mathlib_project/VerifyV4_93_1.lean` (`55` lines, `34 / 34` audited declarations covering all 10 main theorems, 4 Mathlib4 flagship companions, 11 Mathlib4 API bridges, and 9 supporting lemmas)
  - Deep dive report: `mathlib_project/deep_dives_v4/deep_dive_v4_93_1_controlled_invariant_lattice.md` (`174` lines; verified byte-identical to `workspace/deep_dives/deep_dive_93_1_controlled_invariant_lattice.md`)
- **Governing Standard**: `project-summary/04_originality_and_review_standard_v4.md` (Lean `v4.37.0-rc1` + native Mathlib4, isolated clean `/tmp` build, `#print axioms` audit strictly $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$, live 3-dimensional originality verification)
- **Review Date**: `2026-12-01`
- **Final Stage-3 Verdict**: **PASS — Tier 1 Verified Flagship Original**

---

## 1. Executive Summary of Verdict

Case `93-1` (`R19`) passes **Gate 1 (`10 / 10` mandatory checklist items complete, with complete elimination of legacy custom fields in favor of native Mathlib4 `[Field K]`, `Submodule`, `Polynomial K`, `Irreducible`, `[IsAlgClosed K]`, `IsModularLattice` / `IsUpperModularLattice` / `IsLowerModularLattice`, and `IncidenceAlgebra.mu ℤ`, plus verified Shayman 1983 / Heymann 1968 / Fuhrmann–Willems 1980 / Emre–Hautus 1980 / Weisner–Hall–Rota attribution)**, **Gate 2 (isolated clean `/tmp` build of `4,118` jobs in `12.6s` with `0` errors and `0` warnings and `0` `maxHeartbeats` overrides; `34 / 34` audited declarations strictly $\subseteq$ `[propext, Classical.choice, Quot.sound]` with zero `Lean.ofReduceBool`; `0` forbidden tokens, `0` CJK characters, `0` local home-directory path leaks; `42 / 42` distinct `#L` anchors exact; byte-identical workspace sync; and independent from-scratch Python enumeration confirming all 8 `ZMod 2` Brunovsky partitions across cardinality, dimension profile, 2D atoms, and exact poset Möbius values)**, and the **Live 3-Dimensional Originality Audit**.

The formalization establishes a flagship cross-domain theory classifying the order-theoretic (`06C10`) and combinatorial Möbius structure of the lattice $\mathcal{I}(A, B)$ of controlled invariant subspaces (`93B27`) over arbitrary fields and finite fields, with four genuinely original core discoveries uncovered in the live literature and Mathlib4:
1. **7-IFF Field-Dependent Three-Tier Lattice Trichotomy (`M1`–`M4`, `M7`)**: Stated directly on Mathlib4's `ABInvSubmodule A B`, `IsModularLattice`, `IsLowerModularLattice`, `IsUpperModularLattice`, `Polynomial K`, and `Irreducible`: Tier 1 (modular $\iff$ lower semimodular $\iff r = 0 \lor (n = 2 \land m_B = 1)$), Tier 2 (geometric $\iff$ atomistic $\iff r \le 1$), and Tier 3 (graded $\iff$ upper semimodular $\iff$ unit cover jumps $\iff \neg\exists$ monic irreducible $p \in K[X]$ with $2 \le \deg p \le r$), proving universal grading over `[IsAlgClosed K]` versus collapse onto $r \le 1$ over `ZMod 2`, `ZMod 3`, and `ℚ`;
2. **Codimension $r = 1$ Punctured Projective Geometry Exact Möbius Law (`M5`)**: For every finite field $|K| = q$ and controllable pair of codimension $r = 1$ ($n \ge 2$), exact closed formula for $\mu_{\mathcal{I}}(0, W)$ at every $W \in \mathcal{I}(A, B)$ and Mathlib `IncidenceAlgebra.mu ℤ ⊥ ⊤ = (-1)^n q^(n(n-1)/2 - 1)(q - 1)`;
3. **Single-Input Universal Dimension-Independent Möbius Law (`M6`)**: Retaining explicit credit to Fuhrmann–Willems (1980) and Emre–Hautus (1980) for the polynomial divisibility order isomorphism $\mathcal{I}(A, B) \setminus \{\top\} \cong (\mathrm{MonicPoly}_{<n}(K), \mid)$, proving Bézout proper-interval distributivity and deriving `IncidenceAlgebra.mu ℤ ⊥ ⊤ = q - 1` for **every** $n \ge 2$ and **every** finite field $|K| = q$;
4. **Brunovsky Partition 4-Invariant Separation & Sharp Failure Boundaries (`M8`–`M10`)**: Pure-kernel `ZMod 2` Brunovsky census separating `(2, 2)` from `(3, 1)` at identical $(n, m, r) = (4, 2, 2)$ on cardinality (`39 ≠ 37`), dimension profile (`(1, 6, 19, 12, 1) ≠ (1, 5, 18, 12, 1)`), 2D atoms (`2 ≠ 4`), and `IncidenceAlgebra.mu ℤ ⊥ ⊤` (`0 ≠ -8`), plus three arbitrary-field sharp failure boundaries.

Accordingly, `R19 (93-1)` is **ACCEPTED** as a **Tier 1 Verified Flagship Original**.

---

## 2. Gate 1 — Item-by-Item Completion Audit (`M1`–`M10`)

Every mandatory item from the Stage-1 clearance checklist (`M1`–`M10`) was audited directly against `ControlledInvariantLattice.lean`, `VerifyV4_93_1.lean`, and `deep_dive_v4_93_1_controlled_invariant_lattice.md`:

| ID | Stage-1 Mandatory Requirement | Audited Lean Declaration(s) & Exact Lines | Deep Dive Section | Status |
| :--- | :--- | :--- | :--- | :---: |
| **`M1`** | Mathlib-native $(A, B)$-invariance over `[Field K]`, friend feedback equivalence, $n$-step ISA $V^*(W)$, bounded lattice, Grassmann submodularity, unit cover jumps $\implies$ USM & graded, `ABInvSubmodule` `OrderIso` | `abInv_friend_isa_lattice_and_dim_submodularity` (`L1537`), `ABInvSubmodule` (`L12146`), `abInvOrderIsoSubmodule` (`L12178`) | §2.1, §3, §4.1 | **Complete** |
| **`M2`** | Unconditional cover-jump upper bound $\dim V - \dim U \le r$, jump $\ge 2 \implies \exists$ monic irreducible $p \in K[X]$ ($2 \le \deg p \le r$), Birkhoff USM $\implies$ graded, Mathlib `Polynomial` bridge | `universal_cover_jump_and_converse_grading_criterion` (`L3114`), `exists_isMonicIrred_iff_polynomial` (`L10083`) | §3, §4.1 | **Complete** |
| **`M3`** | Heymann feedback cyclicity over arbitrary `[Field K]` (including `ZMod 2`), controllable canonical-form pole placement, complementary reduction, $d$-dim irreducible atom construction | `heymann_lemma` (`L3182`), `heymann_pole_placement_and_irreducible_atom_obstruction` (`L4522`) | §3, §4.1 | **Complete** |
| **`M4`** | **Core Master Theorem**: 7-IFF field-dependent three-tier trichotomy directly on Mathlib `ABInvSubmodule`, `IsModularLattice`, `IsLowerModularLattice`, `IsUpperModularLattice`, `Polynomial K`, `Irreducible` | `controlled_invariant_lattice_field_dichotomy_and_trichotomy` (`L5454`), `mathlib_controlled_invariant_trichotomy` (`L12501–L12549`) | §1, §3, §4.2 | **Complete** |
| **`M5`** | Codimension $r = 1$ ($n \ge 2$) punctured projective geometry + full closed $\mu_{\mathcal{I}}(0, W)$ + universal top law `IncidenceAlgebra.mu ℤ ⊥ ⊤ = (-1)^n q^(n(n-1)/2 - 1)(q - 1)` | `codim1_punctured_pg_and_exact_mobius_formula` (`L6728`), `mobiusABInv_eq_incidence_mu` (`L12443`), `mathlib_codim1_punctured_pg_mobius` (`L12555`) | §1, §3, §4.3 | **Complete** |
| **`M6`** | Single-input ($m = 1, n \ge 2$) 4-part theorem: $b$-avoidance, order iso to `{ p : Polynomial K // p.Monic ∧ p.natDegree < n }` under `∣` (explicit Fuhrmann–Willems / Emre–Hautus credit), Bézout proper-interval distributivity, universal `IncidenceAlgebra.mu ℤ ⊥ ⊤ = q - 1` | `single_input_poly_divisibility_iso_and_mobius_q_minus_1` (`L9055`), `mathlib_single_input_poly_iso_and_mobius` (`L12571–L12631`) | §1, §3, §4.3, §5 | **Complete** |
| **`M7`** | Concrete Mathlib field instantiations: `[IsAlgClosed K]` (always graded & USM) and `ZMod 2`, `ZMod 3`, `ℚ` (Tier 3 collapses onto $r \le 1$) | `algClosed_no_irred_ge2` (`L10097`), `zmod2_exists_irred_quad` (`L10131`), `zmod3_exists_irred_quad` (`L10136`), `rat_exists_irred_quad` (`L10141`), `algebraically_closed_and_finite_field_consequences` (`L10160`) | §3, §4.2 | **Complete** |
| **`M8`** | Pure-kernel `ZMod 2` Brunovsky census for `(1,1,1), (2), (2,1), (3), (2,1,1), (4)` bridged to `Fintype.card (ABInvSubmodule A B)` & `IncidenceAlgebra.mu ℤ ⊥ ⊤`, zero `native_decide` | `zmod2_census_bridge` (`L11115`), `f2_complete_brunovsky_census_and_mobius_invariants` (`L11371`), `mathlib_zmod2_brunovsky_census_and_separation` (`L12636`) | §3, §4.4 | **Complete** |
| **`M9`** | Four-invariant separation of `(2, 2)` vs. `(3, 1)` at $(n, m, r) = (4, 2, 2)$ over `ZMod 2` (`39 ≠ 37`, `(1,6,19,12,1) ≠ (1,5,18,12,1)`, `2 ≠ 4`, `μ = 0 ≠ -8`), zero `native_decide` | `f2_codim2_partition_separation_22_vs_31` (`L11506`), `mathlib_zmod2_brunovsky_census_and_separation` (`L12636–L12678`) | §3, §4.4 | **Complete** |
| **`M10`** | Three sharp failure boundaries over arbitrary `[Field K]` + verified bibliography (Shayman 1983 exact title/venue, Heymann 1968, Basile–Marro 1969, Wonham 1974/1985, Emre–Hautus 1980, Fuhrmann–Willems 1980, Weisner–Hall–Rota) + clean build & axiom audit | `controlled_invariant_sharp_failure_boundaries` (`L11659`), `VerifyV4_93_1.lean` (`L1–L55`, `34 / 34` clean) | §2.2, §4.4, §5, §6 | **Complete** |

**Gate 1 Verdict**: **PASS (`10 / 10` Complete, `0` Partially Complete, `0` Incomplete)**.

---

## 3. Gate 2 — Mathematical, Build, Axiom, Hygiene & Independent Computational Audit

### 3.1 Isolated Clean Build & Exhaustive `#print axioms` Verification
Executed in a fresh isolated `/tmp` directory copying `mathlib_project` excluding `.lake/` and `.git/`, symlinking `.lake/packages` read-only, and running Lean `v4.37.0-rc1`:
- **Isolated Module Build**: `lake build MathlibProject.V4.ControlledInvariantLattice`
  - **Exit Code**: `0` (`12.6s`, `4,118` jobs)
  - **Errors / Warnings**: **`0` errors, `0` warnings** (`0` `maxHeartbeats` overrides)
- **Standalone Axiom Audit**: `lake env lean VerifyV4_93_1.lean`
  - **Exit Code**: `0` (`3.4s`)
  - **Coverage**: **`34 / 34` audited declarations** (all 10 main theorems, 4 Mathlib4 flagship master companions, 11 Mathlib4 API bridges, and 9 supporting lemmas).
  - **Axiom Whitelist Compliance**: Every single declaration (`34 / 34`) depends strictly on `[propext, Classical.choice, Quot.sound]`:
    - `sorryAx`: **`0`**
    - `Lean.ofReduceBool` / `Lean.trustCompiler`: **`0`** (all `ZMod 2` Brunovsky census checks in `M8`–`M9` reduce purely in Lean's kernel via `decide`)
    - Custom `axiom`: **`0`**

### 3.2 Static Hygiene & Sync Integrity Audit
Audited across `ControlledInvariantLattice.lean`, `VerifyV4_93_1.lean`, `deep_dive_v4_93_1_controlled_invariant_lattice.md`, and `workspace/deep_dives/deep_dive_93_1_controlled_invariant_lattice.md`:
- `sorry`: `0`; `admit`: `0`; `native_decide`: `0`; custom `axiom`: `0`; `unsafe`: `0`; `partial def`: `0`; `implemented_by`: `0`; `@[extern`: `0`; `set_option maxHeartbeats`: `0`.
- Dead helper definitions: **`0`** (`subspaceOrderIsoSubmodule` at `L12077` is an intentionally exported public `OrderIso` bridge audited in `VerifyV4_93_1.lean` `L46` and documented in §2.1).
- CJK characters: **`0`** across all files; local home-directory path leaks: **`0`**.
- Workspace deep-dive sync (`WS_DD_SYNC`): **`True`** (byte-identical).
- Deep-dive `#L` line anchors: **`42 / 42` distinct line anchors verified** to exact Lean declarations with zero warnings.

### 3.3 Statement Audit & Independent Python $\mathbb{F}_2$ Brunovsky Enumeration
- **Direct Lean-vs-Prose Check**: Audited all key theorem signatures (`L1537`, `L3114`, `L4522`, `L5454`, `L10160`, `L11659`, `L12077`, `L12146`, `L12501`, `L12555`, `L12571`, `L12636`), confirming exact match between Mathlib4 types (`ABInvSubmodule`, `IsModularLattice`, `IsUpperModularLattice`, `IsLowerModularLattice`, `Polynomial K`, `Irreducible`, `IncidenceAlgebra.mu ℤ`) and prose statements.
- **Independent From-Scratch Python $\mathbb{F}_2$ Subspace & Möbius Enumeration**:
  Constructed all 8 controllable Brunovsky canonical forms $(A, B)$ over $\mathbb{F}_2$, enumerated every subspace $V \le \mathbb{F}_2^n$, filtered for $A V \subseteq V + \operatorname{im} B$, and computed exact cardinality, dimension profile, 2-dimensional atoms, and poset Möbius value $\mu_{\mathcal{I}}(0, \mathbb{F}_2^n)$ from scratch — matching §4.4 verbatim on every single cell:
  - `(1,1,1)`: `card = 16`, `prof = (1, 7, 7, 1)`, `2D atoms = 0`, `μ = -8`
  - `(2)`: `card = 4`, `prof = (1, 2, 1)`, `2D atoms = 0`, `μ = 1`
  - `(2,1)`: `card = 13`, `prof = (1, 5, 6, 1)`, `2D atoms = 0`, `μ = -4`
  - `(3)`: `card = 8`, `prof = (1, 2, 4, 1)`, `2D atoms = 1`, `μ = 1`
  - `(2,1,1)`: `card = 56`, `prof = (1, 11, 29, 14, 1)`, `2D atoms = 0`, `μ = 32`
  - `(4)`: `card = 16`, `prof = (1, 2, 4, 8, 1)`, `2D atoms = 1`, `μ = 1`
  - `(2,2)`: `card = 39`, `prof = (1, 6, 19, 12, 1)`, `2D atoms = 2`, `μ = 0`
  - `(3,1)`: `card = 37`, `prof = (1, 5, 18, 12, 1)`, `2D atoms = 4`, `μ = -8`

**Gate 2 Verdict**: **PASS (100% Clean)**.

---

## 4. Live 3-Dimensional Originality Audit

### 4.1 Search Scope & Verbatim Queries
Live web search queries executed across SIAM, JOTA, Taylor & Francis, Springer, arXiv, Mathlib4, and general academic web (`2026-12-01`):
1. `"controlled invariant subspaces" OR "(A,B)-invariant subspaces" "Mobius" OR "punctured projective" OR "upper semimodular"`
2. `"lattice of (A,B)-invariant subspaces" "graded" OR "modular" OR "irreducible polynomial" OR "Brunovsky"`
3. `"Shayman" 1983 "Geometry of the Algebraic Riccati Equation" SIAM 21 375 395`
4. `"Emre" "Hautus" "1980" "controlled invariant" OR "Fuhrmann" "Willems" "1980"`

### 4.2 Closest Matches (Sorted by Relevance)

1. **P. A. Fuhrmann & J. C. Willems (1980) & E. Emre & M. L. J. Hautus (1980)** — *A study of $(A, B)$-invariant subspaces via polynomial models* (*Int. J. Control* **31**(3), 467–494, 1980); *A polynomial characterization of $(A, B)$-invariant and reachability subspaces* (*SIAM J. Control Optim.* **18**(4), 420–436, 1980)
   - **URL**: `https://doi.org/10.1080/00207178008961055` / `https://doi.org/10.1137/0318032`
   - **Overlap**: Polynomial-model characterization of $(A, B)$-invariant subspaces and the single-input polynomial divisibility correspondence $\mathcal{I}(A, B) \setminus \{\top\} \cong (\mathrm{MonicPoly}_{<n}(K), \mid)$ (explicitly credited in §1, §4.3, and §5.3).
   - **Substantive Difference**: Neither paper establishes the 7-IFF field-dependent three-tier `06C10` lattice trichotomy (`M4`, `M7`), the universal finite-field punctured projective Möbius law (`M5`), the dimension-independent single-input finite-field Möbius law $\mu_{\mathcal{I}}(0, \mathbb{F}_q^n) = q - 1$ (`M6`), or the `(2, 2)` vs. `(3, 1)` 4-invariant separation (`M9`).

2. **G. Basile & G. Marro (1969), W. M. Wonham (1974 / 1985), & M. Heymann (1968)** — *JOTA* **3**(5), 306–315; *Linear Multivariable Control: A Geometric Approach* (Springer); *IEEE TAC* **13**(6), 748–749
   - **Overlap**: Foundational definitions of $(A, B)$-invariance, ISA $V^*(W)$, friend feedback, bounded lattice structure, and Heymann's feedback cyclicity lemma (explicitly credited in §5.1–5.2).
   - **Substantive Difference**: Classical geometric control does not determine the exact 7-IFF `06C10` modularity/geometricity/gradedness/upper-semimodularity trichotomy over arbitrary fields or prove finite-field poset Möbius formulas.

3. **M. A. Shayman (1983)** — *Geometry of the Algebraic Riccati Equation, Parts I & II* (*SIAM J. Control Optim.* **21**(3)&(4), 375–394 & 395–409, 1983)
   - **URL**: `https://doi.org/10.1137/0321022` / `https://doi.org/10.1137/0321023`
   - **Overlap**: Geometric study of invariant/Lagrangian/ARE subspace varieties over $\mathbb{R}$ and $\mathbb{C}$ (accurately attributed in §5.4).
   - **Substantive Difference**: Topological/Grassmannian manifold geometry over $\mathbb{R}/\mathbb{C}$ rather than arbitrary-field `06C10` lattice trichotomies and finite-field Möbius invariants.

4. **L. Weisner (1935), P. Hall (1936), & G.-C. Rota (1964)**
   - **Overlap**: Classical full projective subspace lattice Möbius formula $\mu_{\mathrm{Sub}(\mathbb{F}_q^n)}(0, \mathbb{F}_q^n) = (-1)^n q^{\binom{n}{2}}$ (explicitly credited in §5.5).
   - **Substantive Difference**: Does not cover the punctured projective geometry Möbius law at $r = 1$ (`M5`), the single-input $q - 1$ law (`M6`), or the codimension-2 Brunovsky partition splitting (`M9`).

5. **Mathlib4 (`leanprover-community/mathlib4`)**
   - **Overlap**: Generic `Submodule`, `Polynomial`, `Irreducible`, `IsAlgClosed`, `Mathlib.Order.ModularLattice`, and `Mathlib.Combinatorics.Enumerative.IncidenceAlgebra` — all natively integrated and bridged.
   - **Substantive Difference**: No overlap found within the scope of this search in Mathlib4 for geometric control theory, controlled invariant subspaces, Heymann's lemma, or finite-field subspace/punctured-projective Möbius laws.

### 4.3 Three-Dimensional Originality Verdict
- **Dimension A (Statement Originality)**: **High (Uncovered)** — No overlap found within the scope of this search for the 7-IFF field-dependent three-tier `06C10` trichotomy (`M4`), the punctured projective geometry exact Möbius law (`M5`), the dimension-independent single-input Möbius law $q - 1$ (`M6`), or the `(2, 2)` vs. `(3, 1)` 4-invariant separation (`M9`).
- **Dimension B (Proof Originality)**: **High** — Arbitrary-field Heymann cyclicity + complementary state-space reduction constructing explicit $d$-dimensional irreducible atoms (`M3`), $q$-binomial-free affine fiber bijection for punctured projective Möbius values (`M5`), Bézout proper-interval distributivity without prime factorization (`M6`), and pure-kernel certified `ZMod 2` bitmask censuses bridged directly to `IncidenceAlgebra.mu ℤ` (`M8`–`M9`).
- **Dimension C (Formalization Originality)**: **High** — Landmark `12,682`-line native Mathlib4 formalization (`v4.37.0-rc1`) integrating `Submodule`, `Polynomial`/`Irreducible`, `[IsAlgClosed K]`, `ModularLattice`, and `IncidenceAlgebra.mu ℤ` with `0` errors, `0` warnings, `0` `maxHeartbeats`, and a `12.6s` clean build.
- **Honest Tier Assignment**: **Tier 1 Verified Flagship Original**.

---

## 5. Post-Acceptance Evaluation (Dimensions 3, 4, 5)

- **Dimension 3 (Mathematical Depth & Generality)**: **9.8 / 10** — Arbitrary-field 7-IFF trichotomy coupling linear control directly to polynomial irreducibility in $K[X]$, arbitrary-finite-field closed Möbius laws via `IncidenceAlgebra.mu ℤ`, exact Brunovsky partition separation at $(4, 2, 2)$, and sharp failure boundaries over every `[Field K]`.
- **Dimension 4 (Formalization Engineering & Verification Hygiene)**: **9.8 / 10** — `12,682` lines building in `12.6s` with `0` errors/warnings and `0` `maxHeartbeats` overrides, complete removal of all custom field types, full native Mathlib4 flagship companion theorems (`M4`, `M5`, `M6`, `M8`+`M9`), `34 / 34` standard-axiom verification, and byte-identical workspace deep-dive sync.
- **Dimension 5 (Exposition, Prior-Art Honesty & Accessibility)**: **9.7 / 10** — Crisp 100% English deep dive with beginner-friendly glossary, `42 / 42` exact `#L` anchors, corrected Shayman (1983) attribution, generous explicit credit to Fuhrmann–Willems (1980), Emre–Hautus (1980), and Weisner–Hall–Rota, and verified local Mathlib4 overlap audit.
