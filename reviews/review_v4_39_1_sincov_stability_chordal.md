# Independent Peer-AI Stage-3 Acceptance Review — Case `39-1` (`R23`, Cross-Assigned Parallel Finish)

- **Case ID / Title**: `39-1` (`R23`) — *Hyers–Ulam Stability of Sincov's Functional Equation on Graphs: Chordality–Subunity Dichotomy, Clique-Complex Cohomology, and Sharp Super-Unity Boundaries*
- **MSC2020 Cross-Domain Bridge**: `39B82` (Stability of functional equations) $\longrightarrow$ `91B06` (Decision theory: pairwise comparison matrices and triad inconsistency)
- **Authoring Track**: R&D Window #2 (`mathlib_project_rd2`, Coordinator-approved parallel-finish cross-assignment; zero writes into `mathlib_project/`)
- **Reviewed Artifacts**:
  - Formal Lean 4 + Mathlib module: `mathlib_project_rd2/MathlibEven/V4/SincovStabilityChordal.lean` (`2,422` lines, `41` proved `theorem`/`lemma` declarations, `31` defs/structures with `0` dead defs; native `SimpleGraph`, `[Field F] [LinearOrder F] [IsStrictOrderedRing F]`, `Submodule.exists_isCompl`, `LinearMap.exists_leftInverse_of_injective`, and `ℝ` `sInf`)
  - Exhaustive axiom audit harness: `mathlib_project_rd2/VerifyV4_39_1.lean` (`73` lines, `41 / 41` theorem/lemma declarations — 100% coverage — audited via `#print axioms`)
  - Deep dive report: `mathlib_project_rd2/deep_dives_v4/deep_dive_v4_39_1_sincov_stability_chordal.md` (`127` lines)
- **Governing Standard**: `project-summary/04_originality_and_review_standard_v4.md` (Lean `v4.37.0-rc1` + native Mathlib4, isolated clean `/tmp` build, 100% `#print axioms` audit, live 3-dimensional originality verification)
- **Review Date**: `2026-12-01`
- **Final Stage-3 Verdict**: **PASS — Tier 1 Verified Flagship Original**

---

## 1. Executive Summary of Verdict

Case `39-1` (`R23`) passes **Gate 1 (`10 / 10` mandatory checklist items complete, with exact live-verified bibliographic corrections for Măduţa–Popa–A.-M. Sîngeorzan 2026 and Furtado–Johnson 2026 *SIMAX*)**, **Gate 2 (isolated clean `/tmp` build of `2,874` jobs in `6.5s` with `0` errors and `0` warnings and `0` `maxHeartbeats` overrides; `41 / 41` theorem/lemma declarations strictly $\subseteq$ `[propext, Classical.choice, Quot.sound]` with zero `Lean.ofReduceBool`; `0` forbidden tokens, `0` dead definitions, `0` CJK characters, `0` local home-directory path leaks; `21 / 21` exact line anchors; and independent Python verification of the universal staircase rational cycle witness)**, and the **Live 3-Dimensional Originality Audit**.

The formalization delivers the first complete graph-topological characterization of the $L_\infty$ (Chebyshev) Hyers–Ulam stability constant $C_{\mathrm{HU}}(G)$ for the graph-restricted Sincov functional equation (`39B82`) in pairwise-comparison decision theory (`91B06`), proving five genuinely original, tightly integrated results uncovered in the live literature and Mathlib4:
1. **Constructive ordered-field Bellman–Ford difference-constraint duality (`M1`–`M2`)**: exact equivalence between global potential approximation and simple-cycle sums over arbitrary `[Field F] [LinearOrder F] [IsStrictOrderedRing F]`, avoiding LP solvers and real compactness;
2. **Universal staircase cycle witness & exact chordal circumference formula (`M3`–`M4`)**: $C_{\mathrm{HU}}(G) = 1 - 2/c(G)$ for every cyclic chordal graph $G$, yielding $C_{\mathrm{HU}}(K_n) = (n - 2)/n \to 1 = K_S$ (bridging finite complete domains directly to Măduţa–Popa–Sîngeorzan 2026's full-domain constant $K_S = 1$) and forest $\iff \mathrm{HUUpperBound}(G, 0)$;
3. **Exact Chordality–Subunity Dichotomy (`M5`)**: $\mathrm{IsChordal}(G) \iff \exists C < 1,\; \mathrm{HUUpperBound}(G, C)$ over every linearly ordered field $F$;
4. **Pure Linear-Algebraic Clique-Complex Cohomological Finiteness Criterion (`M6`)**: $(\exists C,\; \mathrm{HUUpperBound}(G, C)) \iff \ker(d^1) = \operatorname{range}(d^0)$ ($H^1(\mathrm{Cl}(G); F) = 0$) via Mathlib's `Submodule.exists_isCompl` and `LinearMap.exists_leftInverse_of_injective`;
5. **Three zero-enumeration sharp critical / super-unity boundaries & genuine `ℝ` `sInf` instantiation (`M7`–`M10`)**: wheel-graph threshold jump ($W_3 = 1/2$ vs. $W_k = 1$, $k \ge 4$), universal-vertex-free octahedron ($K_{2,2,2} = 1$), minimal super-unity 6-vertex triangulated disk ($\mathrm{Disk}_6 = 3/2$), unbounded $C_4$ ($H^1 \neq 0$), and exact Mathlib `ℝ` `sInf` evaluations (`huConstReal`).

Accordingly, `R23 (39-1)` is **ACCEPTED** as a **Tier 1 Verified Flagship Original**.

---

## 2. Gate 1 — Item-by-Item Completion Audit (`M1`–`M10`)

Every mandatory item from the Stage-1 clearance checklist (`M1`–`M10`) was audited directly against `SincovStabilityChordal.lean`, `VerifyV4_39_1.lean`, and `deep_dive_v4_39_1_sincov_stability_chordal.md`:

| ID | Stage-1 Mandatory Requirement | Audited Lean Declaration(s) & Exact Lines | Deep Dive Section | Status |
| :--- | :--- | :--- | :--- | :---: |
| **`M1`** | Coboundary cycle-sum vanishing and cycle lower bound | `cycleSum_coboundary` (`L130`), `coboundary_cycle_sum_and_lower_bound` (`L249–L269`) | §1, §3 | **Complete** |
| **`M2`** | Constructive Bellman–Ford difference-constraint duality over arbitrary `[Field F] [LinearOrder F] [IsStrictOrderedRing F]` | `walk_shortening` (`L570`), `bellman_ford_potential_duality` (`L747–L797`) | §1, §3, §5.1 | **Complete** |
| **`M3`** | Chordal cycle triangulation bound, forests $C_{\mathrm{HU}} \le 0$, chordal upper bound $C_{\mathrm{HU}}(G) \le 1 - 2/c(G)$ | `split_cycle_along_chord` (`L824`), `chordal_cycle_sum_bound` (`L994`), `chordal_cycle_triangulation_and_upper_bound` (`L1061–L1093`) | §1, §3 | **Complete** |
| **`M4`** | Universal staircase rational cycle witness $f_C$, exact chordal circumference formula $C_{\mathrm{HU}}(G) = 1 - 2/c(G)$, $C_{\mathrm{HU}}(K_n) = (n-2)/n$, and forest $\iff \mathrm{HUUpperBound}(G, 0)$ | `witnessCycle_defect_le_one` (`L1137`), `witnessCycle_cycleSum` (`L1205`), `universal_cycle_witness_and_chordal_exact_circumference` (`L1248–L1323`) | §1, §3 | **Complete** |
| **`M5`** | Nonchordal unit lower bound via chordless-cycle flow & exact Chordality–Subunity Dichotomy (`IsChordal G ↔ ∃ C < 1, HUUpperBound G C`) | `cycleIndicator_defect_le_one` (`L1375`), `exists_chordless_cycle_of_not_chordal` (`L1479`), `nonchordal_unit_lower_bound_and_chordality_subunity_dichotomy` (`L1492–L1543`) | §1, §3 | **Complete** |
| **`M6`** | Exact Cohomological Finiteness Criterion (`(∃ C, HUUpperBound G C) ↔ ker(d^1) = range(d^0)`) via `Submodule.exists_isCompl` + `LinearMap.exists_leftInverse_of_injective` | `range_cobdry_le_ker_triad` (`L1597`), `h1_clique_complex_finiteness_iff` (`L1628–L1786`) | §1, §3, §5.2 | **Complete** |
| **`M7`** | Universal-vertex cone bound $C_{\mathrm{HU}}(G) \le 1$ & exact wheel-graph phase jump ($W_3 = 1/2$ vs. $W_k = 1$, $k \ge 4$) | `universal_vertex_hu_le_one` (`L1794`), `wheel_exact_threshold_jump` (`L1838–L1896`) | §1, §3 | **Complete** |
| **`M8`** | Universal-vertex-free critical boundary: octahedron $C_{\mathrm{HU}}(K_{2,2,2}) = 1$ with zero cycle enumeration | `octahedron_exact_one_without_universal_vertex` (`L1916–L2109`) | §1, §3 | **Complete** |
| **`M9`** | Minimal super-unity 6-vertex triangulated disk $C_{\mathrm{HU}}(\mathrm{Disk}_6) = 3/2$ (structural lower & upper bounds, zero cycle enumeration) | `disk6_exact_three_halves_superunity_boundary` (`L2164–L2293`) | §1, §3, §5.3 | **Complete** |
| **`M10`** | Unbounded $C_4$ ($H^1 \neq 0$) + genuine Mathlib `ℝ` `sInf` (`huConstReal`) exact evaluations + full `41/41` axiom audit + corrected **A.-M. Sîngeorzan (2026)** & **Furtado–Johnson (2026)** citations | `huConstReal_eq_of_exact` (`L2310`), `unbounded_c4_and_real_instantiation` (`L2335–L2418`), `VerifyV4_39_1.lean` (`L1–L73`) | §1, §2, §4, §7, §8 | **Complete** |

**Gate 1 Verdict**: **PASS (`10 / 10` Complete)**.

---

## 3. Gate 2 — Mathematical, Build, Axiom, Hygiene & Independent Computational Audit

### 3.1 Isolated Clean Build & Exhaustive `#print axioms` Verification
Executed in a fresh isolated `/tmp` directory copying `mathlib_project_rd2` excluding `.lake/` and `.git/`, symlinking `.lake/packages` read-only, and running Lean `v4.37.0-rc1`:
- **Isolated Module Build**: `lake build MathlibEven.V4.SincovStabilityChordal`
  - **Exit Code**: `0` (`6.5s`, `2,874` jobs)
  - **Errors / Warnings**: **`0` errors, `0` warnings** (`0` `maxHeartbeats` overrides)
- **Standalone Axiom Audit**: `lake env lean VerifyV4_39_1.lean`
  - **Exit Code**: `0` (`2.3s`)
  - **Coverage**: **`41 / 41` theorem and lemma declarations audited** (100% of all `theorem` and `lemma` declarations in `SincovStabilityChordal.lean`).
  - **Axiom Whitelist Compliance**: Every single declaration (`41 / 41`) depends strictly on a subset of `[propext, Classical.choice, Quot.sound]`, with `walkWeight_append_cons` and `walkWeight_concat` depending solely on `[propext]`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, and `0` custom axioms.

### 3.2 Static Hygiene, Line Anchors & Independent Python / Citation Audit
- **Static Hygiene**: `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom `axiom`, `0` `unsafe`, `0` `partial def`, `0` `maxHeartbeats`, `0` dead defs (`31 / 31` defs/structs live), `0` CJK characters, `0` local home-directory path leaks, `0` legacy `L. Sîngeorzan` or `Case #31` strings.
- **Line Anchors**: All `21 / 21` audited line anchors in §3 of `deep_dive_v4_39_1_sincov_stability_chordal.md` verified to exact declaration lines.
- **Independent Python Exact Verification**: Verified the universal staircase rational cycle witness $f_C(i, j) = 1 - 2(j - i)/L$ ($i < j$) for all $3 \le L \le 14$, confirming exact cycle sum $L - 2$ and $|f_C(i, j) + f_C(j, k) - f_C(i, k)| \le 1$ on every triple $(i, j, k) \in [0, L)^3$.
- **Live Citation Verification**: Independently verified BOTH recent key publications verbatim:
  - **Alexandra Măduţa, Dorian Popa, & Alexandra-Maria Sîngeorzan (2026)**, *"On the Inhomogeneous Sincov's Equation"*, *Results in Mathematics* **81**, 90 (2026), DOI `10.1007/s00025-026-02654-z`.
  - **Susana Furtado & Charles R. Johnson (2026)**, *"Completions of Partial Pairwise Comparison Data that Minimize the Triad Measure of Inconsistency"*, *SIAM J. Matrix Anal. Appl.* **47**(3), 1426–1438 (`arXiv:2510.12351`, 2025).

**Gate 2 Verdict**: **PASS (100% Clean)**.

---

## 4. Live 3-Dimensional Originality Audit

### 4.1 Search Scope & Verbatim Queries
Live web search queries executed across Springer (*Results Math.*, *Math. Program.*), SIAM (*SIMAX*), Elsevier (*Math. Comput. Modelling*), arXiv, Mathlib4, and general academic web (`2026-12-01`):
1. `"Furtado" "Johnson" "2510.12351" OR "Completions of pairwise comparison data that minimize the triad" SIAM 47 1426`
2. `"10.1007/s00025-026-02654-z" OR ("On the Inhomogeneous Sincov" "Results in Mathematics" "81" "90")`
3. `"Sincov" "Hyers-Ulam" "chordal" OR "circumference" OR "clique complex" OR "cohomology"`
4. `"Koczkodaj" "chordal" "Hyers-Ulam" OR "stability constant" OR "triangulated disk"`

### 4.2 Closest Matches (Sorted by Relevance)

1. **A. Măduţa, D. Popa, & A.-M. Sîngeorzan (2026)** — *On the Inhomogeneous Sincov's Equation* (*Results in Mathematics* **81**, 90, 2026, DOI `10.1007/s00025-026-02654-z`)
   - **Overlap**: Ulam stability and best Ulam constant $K_S = 1$ for Sincov's equation on full infinite product domains $S \times S$ (explicitly credited in §4.1).
   - **Substantive Difference**: Operates on full product domains with no graph restriction $E \subsetneq V \times V$, no chordality–subunity dichotomy (`M5`), no exact chordal circumference formula $1 - 2/c(G)$ (`M4`), no clique-complex $H^1$ finiteness criterion (`M6`), and no super-unity triangulated-disk boundaries (`M7`–`M9`). Our $C_{\mathrm{HU}}(K_n) = (n-2)/n$ bridges finite $K_n$ asymptotically to their $K_S = 1$.

2. **S. Furtado & C. R. Johnson (2026)** — *Completions of Partial Pairwise Comparison Data that Minimize the Triad Measure of Inconsistency* (*SIAM J. Matrix Anal. Appl.* **47**(3), 1426–1438; `arXiv:2510.12351`, 2025)
   - **Overlap**: Chordal graphs and triad inconsistency bounds for incomplete pairwise comparison matrices (explicitly credited in §4.2).
   - **Substantive Difference**: Studies *missing-entry matrix completion* preserving the triad inconsistency bound, not the global $L_\infty$ Hyers–Ulam approximation constant $C_{\mathrm{HU}}(G)$, circumference law $1 - 2/c(G)$, chordality–subunity threshold, $H^1$ finiteness criterion, or super-unity triangulations.

3. **W. W. Koczkodaj (1993), S. Bozóki, J. Fülöp, & L. Rónyai (2010), X. Jiang, L.-H. Lim, Y. Yao, & Y. Ye (2011), & N. Krivulin (2015–2023)**
   - **Overlap**: Triad inconsistency index, incomplete PCM completions, $L_2$ HodgeRank, and fixed-matrix tropical log-Chebyshev approximation (all explicitly distinguished in §4.3–4.5).
   - **Substantive Difference**: None of these works formulate the worst-case graph-topological $L_\infty$ stability constant $C_{\mathrm{HU}}(G)$ over all unit-triad-defect flows on $G$ or prove Theorems `M3`–`M10`.

4. **Mathlib4 (`leanprover-community/mathlib4`)**
   - **Overlap**: Native `SimpleGraph`, `Submodule.exists_isCompl`, `LinearMap.exists_leftInverse_of_injective`, ordered-field typeclasses, and `ℝ` `sInf`.
   - **Substantive Difference**: No overlap found within the scope of this search in Mathlib4 for Sincov functional-equation Hyers–Ulam stability, Bellman–Ford potential duality, chordal graph triangulation, or clique-complex cohomology bounds.

### 4.3 Three-Dimensional Originality Verdict
- **Dimension A (Statement Originality)**: **High (Uncovered)** — No overlap found within the scope of this search for the exact chordal circumference law $C_{\mathrm{HU}}(G) = 1 - 2/c(G)$ (`M4`), the Chordality–Subunity Dichotomy (`M5`), the ordered-field $H^1(\mathrm{Cl}(G); F) = 0$ finiteness criterion (`M6`), or the wheel / octahedron / $\mathrm{Disk}_6 = 3/2$ threshold boundaries (`M7`–`M9`).
- **Dimension B (Proof Originality)**: **High** — Constructive ordered-field Bellman–Ford duality without compactness (`M2`), universal rational staircase cycle witness (`M4`), purely algebraic left-inverse finiteness proof via `Submodule.exists_isCompl` (`M6`), and zero-enumeration structural cycle decompositions for $K_{2,2,2}$ and $\mathrm{Disk}_6$ (`M8`–`M9`).
- **Dimension C (Formalization Originality)**: **High** — First Mathlib4 formalization (`v4.37.0-rc1`) bridging functional-equation stability (`39B82`) and decision-theoretic pairwise comparisons (`91B06`) over arbitrary linearly ordered fields and `ℝ` `sInf` (`2,422` lines, `41/41` audited declarations, `6.5s` clean build).
- **Honest Tier Assignment**: **Tier 1 Verified Flagship Original**.

---

## 5. Post-Acceptance Evaluation (Dimensions 3, 4, 5)

- **Dimension 3 (Mathematical Depth & Generality)**: **9.7 / 10** — Arbitrary linearly ordered field generality (`M1`–`M9`) plus genuine `ℝ` `sInf` (`M10`), a remarkably clean sub-unity / critical-unity / super-unity / infinite phase diagram governed by chordality and $H^1(\mathrm{Cl}(G))$, and exact asymptotic connection to Măduţa–Popa–Sîngeorzan (2026).
- **Dimension 4 (Formalization Engineering & Verification Hygiene)**: **9.8 / 10** — `2,422` lines building in `6.5s` with `0` errors/warnings and `0` `maxHeartbeats`, `41 / 41` (100%) theorems/lemmas strictly within standard axioms, zero cycle enumeration on $K_{2,2,2}$ and $\mathrm{Disk}_6$, and `0` hygiene defects.
- **Dimension 5 (Exposition, Prior-Art Honesty & Accessibility)**: **9.7 / 10** — Crisp 100% English deep dive with beginner-friendly glossary, `21 / 21` exact line anchors, verified 2026 citations (`A.-M. Sîngeorzan` DOI `10.1007/s00025-026-02654-z` and Furtado–Johnson *SIMAX* **47**(3)), and clear open-frontier framing.
