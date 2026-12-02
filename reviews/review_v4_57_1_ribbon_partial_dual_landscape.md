# Independent Stage-3 Review (v4.0): Case `R25 (57-1)` — Partial-Dual Euler-Genus Optimization Landscapes on Ribbon Graphs

- **Case ID**: `R25 (57-1)` — `RibbonPartialDualLandscape.lean`
- **Track & R&D Window**: Parallel-Finish Cross-Assignment — R&D Window #2 (`mathlib_project_rd2/`)
- **MSC2020 Cross-Domain Route**: `57M15` (Ribbon graphs & Chmutov partial duality) $\longrightarrow$ `05C10` (Topological graph theory) / `90C27` (Combinatorial optimization, discrete convex analysis & $k$-opt local search)
- **Reviewed Artifacts**:
  - `mathlib_project_rd2/MathlibEven/V4/RibbonPartialDualLandscape.lean` (`5,335` lines, `206` live declarations: `100` definitions/structures + `106` theorems/lemmas)
  - `mathlib_project_rd2/VerifyV4_57_1.lean` (`119` lines, `106/106` public `theorem`/`lemma` declarations audited via `#print axioms`)
  - `mathlib_project_rd2/deep_dives_v4/deep_dive_v4_57_1_ribbon_partial_dual_landscape.md` (`118` lines, 100% English, post-patch re-verified)
- **Stage-3 Verdict**: **PASS — Tier 1 Verified Flagship Original** *(passed after Gate-2 bibliographic patch fixing Dress & Wenzel 1991 issue `4(1) → 4(6)`)*

---

## 1. Executive Decision Summary

Case `R25 (57-1)` passes all v4.0 Stage-3 acceptance gates following a rapid Gate-2 prose-bibliography patch (`Dress & Wenzel 1991`, *Appl. Math. Lett.* **4**(6), 55–58, DOI `10.1016/0893-9659(91)90075-7`) and earns **Tier 1 Verified Flagship Original**:

1. **Genuine Cross-Domain Discovery (`57M15 → 05C10 / 90C27`)**: While Chmutov (2009) and Ellis-Monaghan & Moffatt (2013) developed partial-dual algebra and the single-edge genus trichotomy, Chun–Moffatt–Noble–Rueckriemen (2019) proved that spanning quasi-trees form an unweighted $\Delta$-matroid, and Gross–Mansour–Tucker (2020), Yan & Jin (2021), and Chen & Chen (2025) studied global partial-dual genus-distribution polynomials (which discard hypercube adjacency), this work is the first quantitative optimization-landscape analysis of $\gamma_G : 2^E \to \mathbb{Z}$ on the Hamming hypercube $Q_m$ under $k$-opt local search and discrete convexity axioms.
2. **Complete Structural & Extremal Results (`M1`–`M10`)**:
   - Proves the universal closed-form vertex, face, and Euler-genus formula for **all** $2^{2k}$ partial duals of $K_{2, k}$ ($\forall k \ge 2$) and uniqueness of its planar partial duals $A \in \{\emptyset, E\}$;
   - Establishes the **optimal linear $k$-opt escape radius** $\rho(G_r) = 2r = |E|/2$ (matching the universal complement-symmetry ceiling $\lfloor |E|/2 \rfloor$) with strict $+2$ 1-opt barrier across all $4r$ edges for every $r \ge 2$;
   - Proves exact vertex 1-sum genus additivity $\gamma((G_1 \vee G_2)^A) = \gamma(G_1^{A_1}) + \gamma(G_2^{A_2})$ and constructs $t$-fold iterated 1-sums $G_r^{\vee t}$ achieving unbounded trap genus $2t \to 0$ with strict $+2$ barrier and escape radius $2r$;
   - Refutes Dress–Wenzel valuated $\Delta$-matroid and Murota jump M-convexity in **both signs**: $+\gamma_{K_{2, 2r}}$ fails jump M-convexity for all $r \ge 2$, and $-\gamma_{G_{\mathrm{neg5}}}$ fails jump M-convexity (equivalently $+\gamma_{G_{\mathrm{neg5}}}$ fails valuated $\Delta$-matroid / jump M-concavity) on an explicit connected orientable 5-edge witness;
   - Nails down every sharp low-edge and non-orientable boundary: conceptual zero-enumeration threshold $m \le 3$, flat weak trap $C_4 = K_{2,2}$ ($m = 4$), minimal strict trap $D_6$ ($m = 6$, full layer profile `{0:4, 1:6, 2:4, 3:min 2}`), odd Euler genus $\gamma(\text{Möbius}) = 1$, and all five single-edge jumps $\{-2, -1, 0, +1, +2\}$ on a single connected 3-edge non-orientable witness `nonOrient3`.

---

## 2. Gate 1 — Item-by-Item Pre-Coding Checklist Audit (`M1`–`M10`)

All `10 / 10` pre-coding checklist requirements are **Complete**, with exact verified Lean 4 declarations and line ranges in `MathlibEven/V4/RibbonPartialDualLandscape.lean`:

| Item | Requirement | Lean 4 Declarations & Verified Anchors | Deep Dive Section | Status |
| :---: | :--- | :--- | :---: | :---: |
| **M1** | Partial duality involutivity, symmetric-difference law, orientability preservation, connected-component invariance, complement symmetry | `numComponents_partialDual` (`L358`), `partialDual_involutive_and_preserves_orientable` (`L488–L549`) | §1, §3 | **Complete** |
| **M2** | Constructive Euler formula on finite combinatorial maps, $\gamma(G) \ge 0$, and $2 \mid \gamma(G)$ for orientable ribbon graphs | `euler_formula_perm_swaps` (`L883–L1213`), `eulerGenus_nonneg_and_even_of_orientable` (`L1417–L1577`) | §1, §3 | **Complete** |
| **M3** | Single-edge trichotomy $\Delta\gamma \in \{-2, 0, +2\}$ (attributed to Chmutov 2009 / Ellis-Monaghan–Moffatt 2013) & exact strict 1-opt local-min iff `¬IsLoop ∧ ¬IsDualLoop` | `single_flip_delta_trichotomy_and_strict_local_min_iff` (`L1968–L2075`) | §1, §3, §4 | **Complete** |
| **M4** | Conceptual zero-enumeration no-non-global-min theorem for all $m \le 3$ (orientable and non-orientable) | `no_non_global_min_le_3` (`L2085–L2102`) | §1, §3 | **Complete** |
| **M5** | Sharp $r = 1$ weak non-strict trap on orientable $C_4 = K_{2,2}$ ($\gamma = 2$, all 1-neighbors $= 2$, global min $= 0$) | `C4_weak_trap_not_strict` (`L3569–L3654`) | §1, §3 | **Complete** |
| **M6** | Minimal strict non-global 1-opt trap $D_6$ ($m = 6$, $\gamma = 4$, layer $1 = 6$, layer $2 = 4$, layer $3$ hits global min $2$ at $\{0,2,4\}$) | `D6_strict_non_global_min_and_layers` (`L3911–L3967`) | §1, §3 | **Complete** |
| **M7** | Closed-form `(v, f, γ)` for all $2^{2k}$ partial duals of $K_{2,k}$ ($k \ge 2$) & uniqueness of planar partial duals $A \in \{\emptyset, E\}$ | `k2k_numVertices_formula` (`L2745–L3227`), `k2k_eulerGenus_formula` (`L3230–L3257`), `K2_2r_unique_planar_duals` (`L3262–L3347`) | §1, §3 | **Complete** |
| **M8** | Universal linear $k$-opt escape radius $\rho(G_r) = 2r = |E|/2$ with strict $+2$ barrier across all $4r$ edges ($\forall r \ge 2$) | `K2_2r_linear_escape_radius` (`L3378–L3562`) | §1, §3, §5 | **Complete** |
| **M9** | Vertex 1-sum partial-dual genus additivity $\gamma((G_1 \vee G_2)^A) = \gamma(G_1^{A_1}) + \gamma(G_2^{A_2})$ & unbounded $t$-fold genus amplification $G_r^{\vee t}$ | `eulerGenus_partialDual_oneSum` (`L4492–L4518`), `one_sum_genus_additive_and_amplification` (`L4563–L4669`) | §1, §3 | **Complete** |
| **M10** | Double-sign valuated $\Delta$-matroid / jump M-convexity refutation ($+\gamma_{K_{2,2r}}$ & $-\gamma_{G_{\mathrm{neg5}}}$) + Möbius $\gamma=1$ + 3-edge 5-jump non-orientable witness $\{-2,-1,0,+1,+2\}$ + `106/106` axiom audit | `valuated_delta_matroid_failure_and_nonorientable_boundary` (`L5095–L5331`), `VerifyV4_57_1.lean` (`L1–L119`) | §1, §3, §6 | **Complete** |

---

## 3. Gate 2 — Mathematical, Computational, Build & Bibliographic Audit

### 3.1 Isolated Clean Build & Exhaustive Axiom Audit
An isolated clean build directory was constructed under `/tmp` (linking only `.lake/packages`), compiling `MathlibEven.V4.RibbonPartialDualLandscape` from scratch and executing `lake env lean VerifyV4_57_1.lean`:

- **Isolated Clean Build**: **`BUILD_EXIT=0`** in **`8.78s`** (`2,708` jobs, **`0` errors**, **`0` warnings**, **`0` `maxHeartbeats`**).
- **Standalone Axiom Audit (`VerifyV4_57_1.lean`)**: **`VERIFY_EXIT=0`** in **`2.86s`** — **`106 / 106` (100%)** public `theorem` & `lemma` declarations audited (`1` zero-axiom declaration `dart_ext` + `105` strictly `⊆ [propext, Classical.choice, Quot.sound]`, including `iterEdges_eq` & `iterEdges_pos` using `[propext]` only; `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` custom axioms).

### 3.2 Static Hygiene Audit
- **`RibbonPartialDualLandscape.lean`** (`5,335` lines, `283,886` bytes): `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom `axiom`, `0` `unsafe`, `0` `partial def`, `0` `implemented_by`, `0` `@[extern`, `0` `maxHeartbeats`, `0` `maxRecDepth`, `0` dead defs across all `100` definitions/structures, `0` CJK characters, `0` local home-directory path leaks, `0` legacy draft tags, `0` occurrences of the erroneous `"of bouquets"` title.
- **`VerifyV4_57_1.lean`** (`119` lines) & **`deep_dive_v4_57_1_ribbon_partial_dual_landscape.md`** (`118` lines): `0` CJK, `0` local home-directory path leaks, `0` legacy draft tags.

### 3.3 Definitions, Quantifiers & Independent Python Verification
Direct inspection of `k2k_eulerGenus_formula` (`L3230`), `K2_2r_unique_planar_duals` (`L3262`), `D6_strict_non_global_min_and_layers` (`L3911`), `one_sum_genus_additive_and_amplification` (`L4563`), `IsJumpMConvex` (`L4679`), and `valuated_delta_matroid_failure_and_nonorientable_boundary` (`L5095`) confirms exact non-vacuous quantification and native Mathlib4 integration (`Equiv.Perm`, `Equiv.Perm.sumCongr`, `Equiv.swap`, `SimpleGraph.ConnectedComponent`, `Finset.symmDiff`).

Independent Python stdlib verification reproduced every combinatorial formula and finite witness directly from the permutation arrays in `RibbonPartialDualLandscape.lean`:
- **$K_{2,k}$ closed form (`M7`)**: Exhaustively verified all $16$ partial duals of $K_{2,2}$, all $64$ partial duals of $K_{2,3}$, and all $256$ partial duals of $K_{2,4}$ against $v = s_{00} + \max(s_{11}, 2\cdot\mathbf{1}_{s_{11}=0})$, $f = s_{11} + \max(s_{00}, 2\cdot\mathbf{1}_{s_{00}=0})$, and $\gamma = 2 + 2k - v - f$.
- **Weak vs. strict traps (`M5`, `M8`)**: $G_1$ ($m = 4$) has $\gamma = 2$, all 1-neighbors $= 2$, global min $= 0$; $G_2$ ($m = 8$) has $\gamma = 2$, all 1-neighbors $= 4$, $\min_{|B|<4} \gamma(G_2^B) = 2$, and $\gamma(G_2^{A_2}) = 0$.
- **Minimal strict trap $D_6$ (`M6`)**: Exhaustive 64-subset evaluation of `d6FinFun` yields exact layers `{0: {4}, 1: {6}, 2: {4}, 3: {2, 6}, 4: {4}, 5: {6}, 6: {4}}`, attaining global minimum `2` at `{0, 2, 4}` (bitmask `21`).
- **Reverse-sign refutation $G_{\mathrm{neg5}}$ (`M10`)**: Exhaustive 32-subset evaluation of `gNeg5FinFun` confirms for $X = \emptyset, Y = \{0, 1, 4\}, u = 0$ that `f(X) = -4`, `f(Y) = -4`, and both 1-step and 2-step exchange inequalities fail for $f = -\gamma$.
- **Non-orientable witnesses (`M10`)**: Direct 4-flag orbit computation confirms `mobius1` has `(c, v, f, γ) = (1, 1, 1, 1)`, and `nonOrient3` has partial-dual genera `[2, 1, 3, 3, 3, 3, 1, 2]` with single-edge jump spectrum `{-2, -1, 0, +1, +2}`.

### 3.4 Live Bibliographic Verification & Gate-2 Patch Closure
Every citation in `deep_dive_v4_57_1_ribbon_partial_dual_landscape.md` was live-verified via web search:
- **S. Chmutov (2009)**, *"Generalized duality for graphs on surfaces and the signed Bollobás–Riordan polynomial"*, *J. Combin. Theory Ser. B* **99**(3), 617–638 — **Verified**.
- **J. A. Ellis-Monaghan & I. Moffatt (2013)**, *Graphs on Surfaces: Dualities, Polynomials, and Knots*, Springer — **Verified**.
- **C. Chun, I. Moffatt, S. D. Noble, & R. Rueckriemen (2019)**, *"Matroids, delta-matroids and embedded graphs"*, *J. Combin. Theory Ser. A* **167**, 7–59 — **Verified**.
- **J. L. Gross, T. Mansour, & T. W. Tucker (2020)**, *"Partial duality for ribbon graphs, I: Distributions"*, *European J. Combin.* **86**, 103084 — **Verified**.
- **Q. Yan & X. Jin (2021)**, *"Counterexamples to a conjecture by Gross, Mansour, and Tucker on partial-dual genus polynomials of ribbon graphs"*, *European J. Combin.* **93**, 103285 — **Verified** (Stage-1 title fix confirmed).
- **Q. Chen & Y. Chen (2025)**, *"Partial-duals for plane ribbon graphs"*, *J. Algebraic Combin.* **62**(2), 36, DOI `10.1007/s10801-025-01465-9` (`arXiv:2204.08010`) — **Verified**.
- **K. Murota (2006)**, *"M-convex functions on jump systems: A general framework for minsquare graph factor problem"*, *SIAM J. Discrete Math.* **20**(1), 213–226 — **Verified**.
- **Gate-2 Patch Applied & Re-Verified**: Initial submission cited **A. W. M. Dress & W. Wenzel (1991)** as *Appl. Math. Lett.* `4(1), 55–58` (and listed `VerifyV4_57_1.lean` as `L1–L120`). Live DOI check (`10.1016/0893-9659(91)90075-7`) confirmed **Vol. 4, Issue 6, pp. 55–58** (and Dress & Wenzel 1992 *Adv. Math.* **93**(2), 214–250). R&D Window #2 patched `L52`, `L72`, and `L90`; independent re-verification confirmed `4(1)` count = `0`, `4(6)` count = `2`, `93(2), 214–250` count = `1`, `L1–L119` count = `1`.

---

## 4. Live 3-Dimensional Originality Audit

### 4.1 Verbatim Search Queries & Scope
- **Scope**: Live scholarly web search across topological graph theory (`57M15`), ribbon graphs, partial-dual genus polynomials, delta-matroids, valuated delta-matroids, and discrete convex analysis (`90C27`), plus Mathlib4 library overlap check.
- **Verbatim Queries**:
  1. `"partial dual" "Euler genus" ("valuated delta-matroid" OR "jump M-convex" OR "k-opt" OR "escape radius" OR "local minimum") ribbon graph`
  2. `"A greedy-algorithm characterization of valuated" Dress Wenzel "Applied Mathematics Letters" 1991 "55" issue OR doi`
  3. `"M-convex functions on jump systems" Murota 2006 "SIAM Journal on Discrete Mathematics"`
  4. `"Counterexamples to a conjecture by Gross, Mansour, and Tucker on partial-dual genus polynomials of ribbon graphs" Yan Jin 2021 AND "Partial-duals for plane ribbon graphs" Chen Chen 2025`
  5. `"Matroids, delta-matroids and embedded graphs" Chun Moffatt Noble Rueckriemen 2019 AND "Partial duality for ribbon graphs, I: Distributions" Gross Mansour Tucker 2020`

### 4.2 Closest Prior Literature (Sorted by Relevance)
1. **C. Chun, I. Moffatt, S. D. Noble, & R. Rueckriemen (2019), *JCTA* 167, 7–59**: Establishes the unweighted $\Delta$-matroid $D(G)$ for spanning quasi-trees and twist-width correspondence with Euler genus, but does **not** test whether $\pm \gamma_G$ satisfies Dress–Wenzel valuated $\Delta$-matroid or Murota jump M-convexity axioms, nor does it analyze $k$-opt local-search escape radii on $Q_m$.
2. **J. L. Gross, T. Mansour, & T. W. Tucker (2020); Q. Yan & X. Jin (2021); Q. Chen & Y. Chen (2025)**: Study partial-dual genus polynomials $\partial\varepsilon_G(z)$ (global frequency distributions and planarity preservation), forgetting the Hamming-cube neighborhood topology required for local minima and $k$-opt barriers.
3. **S. Chmutov (2009); J. A. Ellis-Monaghan & I. Moffatt (2013)**: Foundational partial-dual algebra and single-edge genus trichotomy (explicitly credited in `M1`/`M3`).
4. **A. W. M. Dress & W. Wenzel (1991/1992); K. Murota (2006)**: Positive theory of valuated $\Delta$-matroids and jump M-convex functions; no prior application or refutation for partial-dual Euler genus.

### 4.3 Three-Dimensional Originality Verdict
- **Statement Originality (Tier 1 — Flagship Original)**: First formulation and complete resolution of the partial-dual Euler-genus optimization landscape on $Q_m$: double-sign refutation of valuated $\Delta$-matroid / jump M-convexity, universal closed-form $K_{2,k}$ partial-dual genus formula, optimal linear escape radius $\rho(G_r) = |E|/2$, exact 1-sum genus amplification, and sharp low-edge ($m \le 3$, $C_4$, $D_6$) and non-orientable 5-jump boundaries.
- **Proof Originality (Tier 1 — Flagship Original)**: Conceptual zero-enumeration $m \le 3$ proof via complement symmetry; uniform orbit-labeling proof of the exact $(v, f, \gamma)$ formula for all $K_{2,k}$ ($k \ge 2$); algebraic dart-permutation 1-sum genus additivity; and constructive Euler-formula proof via `numCycles_mul_swap`.
- **Formalization Originality (High — First in Lean 4 / Mathlib4)**: Zero prior Lean 4 / Mathlib4 formalization of 4-flag ribbon graphs, Chmutov partial duality, combinatorial Euler genus, orientability, vertex 1-sums, or jump M-convexity.

---

## 5. Post-Acceptance Evaluation (Dimensions 3, 4, 5)

- **Dimension 3 — Mathematical Significance & Cross-Domain Depth (`4.9 / 5`)**: Resolves a sharply motivated bridge between topological graph theory (`57M15`) and discrete convex optimization (`90C27`), achieving the exact theoretical upper bound $\rho = |E|/2$ and ruling out discrete-convexity algorithms in both signs.
- **Dimension 4 — Formalization Engineering & Mathlib Integration (`5.0 / 5`)**: `5,335` LOC compiling cleanly in `8.78s` with `0` warnings, `106/106` public declarations audited (`1` axiom-free + `105` standard), `0` dead defs, clean use of `Equiv.Perm`, `SimpleGraph.ConnectedComponent`, and `Finset.symmDiff`.
- **Dimension 5 — Reproducibility, Hygiene & Exposition (`4.9 / 5`)**: Clean beginner glossary, exact 1-to-1 `M1`–`M10` anchor map, explicit non-claims, and all bibliographic citations live-verified post-patch.

---

## 6. Final Verdict

**PASS — Tier 1 Verified Flagship Original** (`R25 / 57-1` accepted following Gate-2 citation patch; 3-way synced across `independent-reviews/v4/`, top-level `independent-reviews/`, and `independent-reviews/README.md`).
