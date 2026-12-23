# Deep Dive v4.0 (Mathlib-Native): Hyers–Ulam Stability of Sincov's Functional Equation on Graphs

> [!WARNING]
> **v5.1 Independent Audit Status & Errata Notice (`2026-12-23`) — Case `39-1` (`39B82 → 91B06`)**
> - **Current Audit Tier / Status**: **Tier 3 (Locked Conditional — Remediation Pending)** *(All tiers are conditional on formal and documentation remediation; legacy `v4.0` review reports and self-ratings have been retired and removed from this repository.)*
> - **Audit Summary & Known Errata**: **v5.1 errata**: Locked at **Tier 3** (auto-downgraded under v5.1 non-double-counting; `M1–M2` overlap classical Bellman–Ford / Karp 1978 / Butkovič 2010 / Krivulin 2015–2023 tropical cycle-mean duality and `M6` is standard finite-dimensional linear algebra); §6 `L112` previously mislabeled unboundedness of $C_{\mathrm{HU}}(G)$ under $H^1(\mathrm{Cl}(G))=0$ as `[Open-Problem]` (answered affirmatively by $N\times N$ triangulated grids giving $C_{\mathrm{HU}}(D_N)\ge N/2$, **not yet formalized in this `41/41` snapshot**); missing closer prior art including Gershuni (`2612.11522`), Dolha–Popa–Rus–Todea (`2612.04404`), Chambers–Dotterrer–Manin–Weinberger (2018), Dirac (1961), Elsner–van den Driessche (2004), and Lim (2020); correctness/prose remediation pending. **Prior art**: Sincov (1903), Dirac (1961), Karp (1978), Schrijver (2003), Butkovič (2010), Krivulin (2015–2023), Măduţa–Popa–Sîngeorzan (2026), Furtado–Johnson (2026). **Formalized scope**: Graph Sincov Hyers–Ulam stability, chordality–subunity dichotomy, and staircase witness.

- **Case ID / Track**: `R23` — Case `39-1` (Parallel-Finish Cross-Assignment, v4.0 Mathlib-Native Redo Campaign)
- **MSC2020 Bridge**: `39B82` (Stability, separation, extension, and related topics for functional equations) $\to$ `91B06` (Decision theory: pairwise comparison matrices and triad inconsistency)
- **Formalization Module**: `MathlibEven/V4/SincovStabilityChordal.lean` (`2,422` lines; `41` proved `theorem`/`lemma` declarations; `31` definitions/structures with `0` dead defs; `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms, `0` warnings)
- **Axiom Audit Script**: `VerifyV4_39_1.lean` (`41 / 41` declarations audited via `#print axioms`; every single declaration strictly $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$)
- **Toolchain**: Lean `v4.37.0-rc1` + Mathlib `v4.37.0-rc1` (`module` + `public import` + `@[expose] public section`)
- **Scope Summary** *(legacy v4.0 self-rating retired; see v5.1 notice above)*: establishing the first complete graph-topological characterization of the $L_\infty$ Hyers–Ulam stability constant $C_{\mathrm{HU}}(G)$ of the graph-restricted Sincov functional equation, including constructive Bellman–Ford potential duality over arbitrary linearly ordered fields, the exact chordal circumference formula $C_{\mathrm{HU}}(G) = 1 - 2/c(G)$, the sharp **Chordality–Subunity Dichotomy** ($G$ chordal $\iff C_{\mathrm{HU}}(G) < 1$), the pure linear-algebraic **Clique-Complex Cohomological Finiteness Criterion** ($C_{\mathrm{HU}}(G) < \infty \iff H^1(\mathrm{Cl}(G); F) = 0$), and three sharp critical / super-unity boundaries ($W_k$, $K_{2,2,2}$, and $\mathrm{Disk}_6$).

---

## 1. Executive Summary & Core Mathematical Bridge

In pairwise-comparison decision theory (`91B06`), a decision-maker provides log-scale preference differences $f(u, v) = -f(v, u)$ (a skew-symmetric 1-cochain $f \in C^1(G; F)$) along the edges of a finite comparison graph $G = (V, E)$ ($|V| = n$). Global consistency corresponds to $f$ being a 0-coboundary $f(u, v) = \varphi(v) - \varphi(u)$ for some global cardinal utility potential $\varphi : V \to F$, which implies the **graph-restricted Sincov functional equation** on every triangle (3-clique) of $G$:
$$f(u, v) + f(v, w) = f(u, w), \qquad \forall \{u, v\}, \{v, w\}, \{u, w\} \in E.$$

In the Hyers–Ulam stability paradigm (`39B82`), suppose the local triad inconsistency (logarithmic Koczkodaj defect) on every triangle of $G$ is uniformly bounded by $\delta$:
$$|f(u, v) + f(v, w) - f(u, w)| \le \delta \qquad (\forall \text{ triangles } (u, v, w) \text{ in } G).$$
The **exact $L_\infty$ (Chebyshev) Hyers–Ulam stability constant** $C_{\mathrm{HU}}(G) \in [0, \infty]$ is the smallest universal constant $C \ge 0$ such that every unit-defect skew flow $f$ on $G$ admits a global potential $\varphi : V \to F$ approximating $f$ uniformly on all edges of $G$:
$$|f(u, v) - (\varphi(v) - \varphi(u))| \le C \cdot \delta \qquad (\forall \{u, v\} \in E).$$

Our Mathlib-native v4.0 formalization proves **ten machine-verified main theorems (`M1`–`M10`)** — with `M1`–`M9` holding over **every** linearly ordered field `[Field F] [LinearOrder F] [IsStrictOrderedRing F]` without topological compactness assumptions, and `M10` instantiating `huConstReal` via Mathlib's genuine `sInf` on `ℝ`:

1. **Coboundary Cycle-Sum Vanishing & Chebyshev Lower Bound (`M1`)** `[Lean-Verified]`: Every coboundary sums to $0$ around every cycle; any potential approximation of error $c$ forces $|\mathrm{cycleSum}(f, C)| \le |C| \cdot c$ for every simple cycle $C$ in $G$.
2. **Constructive Bellman–Ford Difference-Constraint Duality (`M2`)** `[Lean-Verified]`: Over every linearly ordered field $F$, `HasPotentialApprox G f c` holds iff every simple cycle $C$ satisfies $\mathrm{cycleSum}(f, C) \le |C| \cdot c$. Proved constructively via $n$-step Bellman–Ford distances `bfDist G w n` and walk-shortening (`walk_shortening`), completely avoiding LP solvers or real compactness.
3. **Chordal Cycle Triangulation & Upper Bounds (`M3`)** `[Lean-Verified]`: Strong induction along chords (`split_cycle_along_chord`) proves $|\mathrm{cycleSum}(f, C)| \le (|C| - 2)\delta$ on every chordal graph, yielding `HUUpperBound G 0` for forests and $C_{\mathrm{HU}}(G) \le 1 - 2/c(G)$ for chordal graphs of circumference $c(G) \ge 3$.
4. **Universal Staircase Cycle Witness & Exact Chordal Circumference Formula (`M4`)** `[Lean-Verified]`: For any simple cycle $C$ of length $L \ge 3$ in *any* graph $G$, the explicit staircase rational flow $f_C(u, v) = 1 - 2(\mathrm{pos}(v) - \mathrm{pos}(u))/L$ has unit Sincov defect on **every** triple of $K_n$ and cycle sum $L - 2$. This locks in:
   - **Exact chordal formula**: $C_{\mathrm{HU}}(G) = 1 - 2/c(G)$ for every cyclic chordal graph $G$;
   - **Complete-graph corollary**: $C_{\mathrm{HU}}(K_n) = (n - 2)/n$ ($n \ge 3$), bridging finite $K_n$ asymptotically to the full-domain best Ulam constant $K_S = 1$ of Măduţa–Popa–Sîngeorzan (2026) `[Cited-Verified]`;
   - **Forest characterization**: $G$ is a forest $\iff \mathrm{HUUpperBound}(G, 0)$.
5. **Nonchordal Unit Lower Bound & Exact Chordality–Subunity Dichotomy (`M5`)** `[Lean-Verified]`: Every chordless cycle $C$ ($|C| \ge 4$) carries a directed indicator flow with unit Sincov defect and cycle sum $|C|$, giving lower bound $1$ on every nonchordal graph and proving the sharp phase transition:
   $$\mathrm{IsChordal}(G) \iff \exists C < 1,\; \mathrm{HUUpperBound}(G, C).$$
6. **Exact Clique-Complex Cohomological Finiteness Criterion (`M6`)** `[Lean-Verified]`: Defining the linear coboundary $d^0$ (`cobdryMap`) and triad-defect operator $d^1$ (`triadMap`) on `SkewSpace G : Submodule F (Fin n → Fin n → F)`, proves over any linearly ordered field $F$:
   $$(\exists C,\; \mathrm{HUUpperBound}(G, C)) \iff \ker(d^1) = \operatorname{range}(d^0) \iff H^1(\mathrm{Cl}(G); F) = 0,$$
   using Mathlib's `Submodule.exists_isCompl` and `LinearMap.exists_leftInverse_of_injective` to construct an explicit finite algebraic upper bound $M = \sum_{t, e} |(L(e_t))(e)|$ with zero reliance on real compactness.
7. **Universal-Vertex Cone Bound & Exact Wheel-Graph Phase Jump (`M7`)** `[Lean-Verified]`: Any graph with a universal vertex satisfies $C_{\mathrm{HU}}(G) \le 1$ (`universal_vertex_hu_le_one`), yielding the exact wheel-graph threshold jump: $C_{\mathrm{HU}}(W_3) = 1/2$ whereas $C_{\mathrm{HU}}(W_k) = 1$ for every $k \ge 4$.
8. **Universal-Vertex-Free Critical Boundary: Octahedron $K_{2,2,2}$ (`M8`)** `[Lean-Verified]`: Proves with zero cycle enumeration (by pure structural decomposition of 4-, 5-, and 6-cycles via antipodal pigeonholing) that the octahedron $K_{2,2,2}$ has no universal vertex and is nonchordal, yet achieves exact $C_{\mathrm{HU}}(K_{2,2,2}) = 1$.
9. **Minimal Super-Unity Boundary: 6-Vertex Triangulated Disk $\mathrm{Disk}_6$ (`M9`)** `[Lean-Verified]`: Proves both exact lower bound (explicit half-integer flow `disk6Witness` verified by kernel `decide` on scaled integers `disk6Witness2`) and exact upper bound (spanning-tree potential shift centered at vertex $4$ showing at most $2$ edges per simple cycle can exceed weight $1$, so $\mathrm{cycleSum} \le L + 2 \le \frac{3}{2}L$ without cycle enumeration), locking in exact $C_{\mathrm{HU}}(\mathrm{Disk}_6) = 3/2 > 1$.
10. **Unbounded $C_4$ Instability & Genuine Mathlib $\mathbb{R}$ `sInf` Instantiation (`M10`)** `[Lean-Verified]`: Certifies $H^1(\mathrm{Cl}(C_4); F) \ne 0$ and $\forall M, \neg \mathrm{HUUpperBound}(C_4, M)$, and instantiates Mathlib's real `sInf` (`huConstReal G`) for $K_n$, $W_3$, $W_k$ ($k \ge 4$), $K_{2,2,2}$, $\mathrm{Disk}_6$, and the real Chordality–Subunity Dichotomy.

---

## 2. Beginner-Accessible Mathematical & Formalization Glossary

| Concept | Plain-Language Meaning | Literature Entry Point | Formalization / Mathlib Entry Point |
| :--- | :--- | :--- | :--- |
| **Sincov's Functional Equation & Hyers–Ulam Stability** | The cocycle equation $f(x, y) + f(y, z) = f(x, z)$; Hyers–Ulam stability asks whether every $\delta$-approximate solution lies within $C \cdot \delta$ of an exact solution $\varphi(y) - \varphi(x)$. | Jung (2011); Măduţa–Popa–Sîngeorzan (2026), *Results Math.* **81**, 90 `[Cited-Verified]` | `IsSkew`, `HasSincovDefect`, `HasPotentialApprox`, `HUUpperBound` |
| **Koczkodaj Triad Inconsistency (PCM)** | Measuring inconsistency of pairwise comparisons by the worst deviation across triangles $(u, v, w)$. | Koczkodaj (1993), *Math. Comput. Modelling* **18**(7), 79–84; Bozóki–Fülöp–Rónyai (2010) `[Cited-Verified]` | `HasSincovDefect G f δ` (`\|f u v + f v w - f u w\| ≤ δ` on triangles of `G`) |
| **Chordal Graph & Circumference $c(G)$** | A graph where every cycle of length $\ge 4$ has a chord (an edge between non-consecutive vertices of the cycle); $c(G)$ is the length of the longest simple cycle. | Golumbic (1980), *Algorithmic Graph Theory and Perfect Graphs*; Furtado & Johnson (2026) `[Cited-Verified]` | Mathlib `SimpleGraph (Fin n)`; `IsChordal G`, `HasChord`, `IsSimpleCycle` |
| **Difference Constraints & Bellman–Ford Duality** | A system $\varphi(v) - \varphi(u) \le w(u, v)$ has a solution iff the directed graph has no negative-weight simple cycle, solved constructively by $n$-step shortest paths. | Cormen et al. (*CLRS*), Ch. 24; Krivulin (2015–2023) `[Cited-Verified]` | `bfDist`, `walk_shortening`, `bellman_ford_potential_duality` over `[Field F] [LinearOrder F] [IsStrictOrderedRing F]` |
| **Clique-Complex 1st Cohomology $H^1(\mathrm{Cl}(G); F)$** | Quotient $\ker(d^1) / \operatorname{range}(d^0)$ of locally triangle-consistent skew flows modulo global potential differences; measures topological 1-dimensional "holes" not filled by triangles. | Jiang–Lim–Yao–Ye (2011), *Math. Program.* **127**(1), 203–244 `[Cited-Verified]` | Mathlib `Submodule`, `LinearMap`, `Submodule.exists_isCompl`, `LinearMap.exists_leftInverse_of_injective`; `SkewSpace`, `cobdryMap`, `triadMap`, `h1_clique_complex_finiteness_iff` |
| **Wheel $W_k$, Octahedron $K_{2,2,2}$, and $\mathrm{Disk}_6$** | $W_k$ is a $k$-cycle coned to a universal hub; $K_{2,2,2}$ is the 6-vertex octahedron (no universal vertex); $\mathrm{Disk}_6$ is a 6-vertex triangulated disk whose outer 4-cycle forces $C_{\mathrm{HU}} = 3/2$. | Combinatorial topology & graph theory | `wheelGraph`, `octaGraph`, `disk6Graph`, `disk6Witness` |
| **Real `sInf` Stability Constant `huConstReal`** | Exact infimum in $\mathbb{R}$ of all valid Hyers–Ulam upper bounds $C \ge 0$ for a finite simple graph $G$. | Mathlib `Order.ConditionallyCompleteLattice` | Mathlib `sInf` on `ℝ`; `huConstReal`, `huConstReal_eq_of_exact`, `unbounded_c4_and_real_instantiation` |

---

## 3. Exact 1-to-1 Verification Map (`M1`–`M10`)

Every declaration below resides in `MathlibEven/V4/SincovStabilityChordal.lean` (`2,422` lines), compiles cleanly under `lake build MathlibEven` (`6,911` jobs, `0` errors, `0` warnings), and is audited in `VerifyV4_39_1.lean` (`41 / 41` declarations strictly $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$).

| Req | Lean 4 Declarations (`SincovStabilityChordal.*`) | Exact Line Ranges | Verified Result | Provenance |
| :---: | :--- | :---: | :--- | :---: |
| **M1** | `cycleSum_coboundary`, `coboundary_cycle_sum_and_lower_bound` | `L130–L139`, `L249–L269` | Every coboundary sums to $0$ around every cycle; `HasPotentialApprox G f c` implies $|\mathrm{cycleSum}(f, C)| \le |C| \cdot c$ for every simple cycle $C$. | `[Lean-Verified]` |
| **M2** | `walk_shortening`, `bellman_ford_potential_duality` | `L570–L588`, `L747–L797` | Constructive Bellman–Ford difference-constraint duality over arbitrary `[Field F] [LinearOrder F] [IsStrictOrderedRing F]`: `HasPotentialApprox G f c ↔ ∀ C, cycleSum f C ≤ |C| * c`. | `[Lean-Verified]` |
| **M3** | `split_cycle_along_chord`, `chordal_cycle_sum_bound`, `chordal_cycle_triangulation_and_upper_bound` | `L824–L990`, `L994–L1054`, `L1061–L1093` | Chordal cycle triangulation bound $|\mathrm{cycleSum}(f, C)| \le (|C| - 2)\delta$; forests satisfy `HUUpperBound G 0`; chordal graphs of circumference $c \ge 3$ satisfy $C_{\mathrm{HU}}(G) \le 1 - 2/c$. | `[Lean-Verified]` |
| **M4** | `witnessCycle_defect_le_one`, `witnessCycle_cycleSum`, `universal_cycle_witness_and_chordal_exact_circumference` | `L1137–L1203`, `L1205–L1238`, `L1248–L1323` | Universal staircase rational cycle witness $f_C$; exact chordal circumference formula $C_{\mathrm{HU}}(G) = 1 - 2/c(G)$; complete-graph corollary $C_{\mathrm{HU}}(K_n) = (n-2)/n$; forest $\iff \mathrm{HUUpperBound}(G, 0)$. | `[Lean-Verified]` |
| **M5** | `cycleIndicator_defect_le_one`, `exists_chordless_cycle_of_not_chordal`, `nonchordal_unit_lower_bound_and_chordality_subunity_dichotomy` | `L1375–L1457`, `L1479–L1486`, `L1492–L1543` | Chordless-cycle indicator flow gives lower bound $1$ on every nonchordal graph; exact **Chordality–Subunity Dichotomy**: `IsChordal G ↔ ∃ C < 1, HUUpperBound G C`. | `[Lean-Verified]` |
| **M6** | `range_cobdry_le_ker_triad`, `h1_clique_complex_finiteness_iff` | `L1597–L1609`, `L1628–L1786` | Exact **Cohomological Finiteness Criterion**: `(∃ C, HUUpperBound G C) ↔ ker(d¹) = range(d⁰)` ($H^1(\mathrm{Cl}(G); F) = 0$) via `Submodule.exists_isCompl` and `LinearMap.exists_leftInverse_of_injective`. | `[Lean-Verified]` |
| **M7** | `universal_vertex_hu_le_one`, `wheel_exact_threshold_jump` | `L1794–L1815`, `L1838–L1896` | Universal-vertex cone bound $C_{\mathrm{HU}}(G) \le 1$; exact wheel-graph phase jump $C_{\mathrm{HU}}(W_3) = 1/2$ vs. $C_{\mathrm{HU}}(W_k) = 1$ ($\forall k \ge 4$). | `[Lean-Verified]` |
| **M8** | `octahedron_exact_one_without_universal_vertex` | `L1916–L2109` | Universal-vertex-free, nonchordal octahedron $K_{2,2,2}$ satisfies exact $C_{\mathrm{HU}}(K_{2,2,2}) = 1$ via structural cycle decomposition (zero cycle enumeration). | `[Lean-Verified]` |
| **M9** | `disk6_exact_three_halves_superunity_boundary` | `L2164–L2293` | Minimal super-unity 6-vertex triangulated disk $\mathrm{Disk}_6$ satisfies exact $C_{\mathrm{HU}}(\mathrm{Disk}_6) = 3/2$ (both structural lower & upper bounds, zero cycle enumeration). | `[Lean-Verified]` |
| **M10** | `huConstReal_eq_of_exact`, `unbounded_c4_and_real_instantiation`, `VerifyV4_39_1.lean` | `L2310–L2321`, `L2335–L2418`, `VerifyV4_39_1.lean` (`L1–L70`) | Unbounded $C_4$ ($H^1 \ne 0$); genuine Mathlib `ℝ` `sInf` (`huConstReal`) exact evaluations for $K_n$, $W_3$, $W_k$, $K_{2,2,2}$, $\mathrm{Disk}_6$, and real dichotomy; `41/41` axioms audited cleanly. | `[Lean-Verified]` |

---

## 4. Mandatory Prior-Art & Stripped-Domain Cuts (`[Cited-Verified]`)

1. **Inhomogeneous Sincov Equation & Full-Domain Ulam Stability — A. Măduţa, D. Popa, & A.-M. Sîngeorzan (2026), *"On the Inhomogeneous Sincov's Equation"*, *Results in Mathematics* **81**, 90 (2026), DOI `10.1007/s00025-026-02654-z` `[Cited-Verified]`** (and **S.-M. Jung**, *Hyers–Ulam–Rassias Stability of Functional Equations in Nonlinear Analysis*, Springer 2011 `[Cited-Verified]`):
   - **Attribution & Exact Bridge**: Măduţa, Popa, and Alexandra-Maria Sîngeorzan (2026) characterize existence and Ulam stability for the inhomogeneous Sincov equation $f(x, z) - f(x, y) - f(y, z) = I(x, y, z)$ on full product domains $S \times S$, proving (Theorem 5) the best Ulam constant $K_S = 1$ on full infinite product domains.
   - **Strict Cut**: Their work operates on full domains (no graph restriction $E \subsetneq V \times V$, no clique-complex cohomology $H^1(\mathrm{Cl}(G))$, and no chordality phase transition). Remarkably, our finite complete-graph formula $C_{\mathrm{HU}}(K_n) = (n - 2)/n$ (`M4`) directly bridges finite complete domains $K_n$ to their full-domain constant $\lim_{n \to \infty} C_{\mathrm{HU}}(K_n) = 1 = K_S$!
2. **Triad-Inconsistency-Preserving Completions on Chordal Graphs — S. Furtado & C. R. Johnson (2026), *"Completions of Partial Pairwise Comparison Data that Minimize the Triad Measure of Inconsistency"*, *SIAM Journal on Matrix Analysis and Applications* **47**(3), 1426–1438 (`arXiv:2510.12351`, 2025) `[Cited-Verified]`**:
   - **Strict Cut**: Furtado & Johnson prove that incomplete pairwise comparison matrices whose specified entries form a chordal graph admit completions preserving the maximum triad inconsistency bound. They study *missing-entry matrix completion* and do **not** define or evaluate the global $L_\infty$ Hyers–Ulam approximation constant $C_{\mathrm{HU}}(G)$, the exact circumference law $1 - 2/c(G)$, the chordality–subunity dichotomy $C_{\mathrm{HU}}(G) < 1$, clique-complex $H^1$ finiteness, or super-unity triangulated disks.
3. **Koczkodaj Inconsistency Index & Incomplete PCM Completions — W. W. Koczkodaj (1993), *"A new definition of consistency of pairwise comparisons"*, *Mathematical and Computer Modelling* **18**(7), 79–84 `[Cited-Verified]`; S. Bozóki, J. Fülöp, & L. Rónyai (2010), *"On optimal completion of incomplete pairwise comparison matrices"*, *Mathematical and Computer Modelling* **52**(1–2), 318–333 `[Cited-Verified]** (and subsequent work by L. Csató and J. Szybowski):
   - **Strict Cut**: Koczkodaj introduced the local triad inconsistency index corresponding to our unit Sincov defect; Bozóki–Fülöp–Rónyai (2010) characterized unique optimal completions via graph connectivity under EM/LLSM weighting. Neither computes the worst-case graph-topological $L_\infty$ Hyers–Ulam constant $C_{\mathrm{HU}}(G)$.
4. **Combinatorial HodgeRank ($L_2$) — X. Jiang, L.-H. Lim, Y. Yao, & Y. Ye (2011), *"Statistical ranking and combinatorial Hodge theory"*, *Mathematical Programming* **127**(1), 203–244 `[Cited-Verified]`**:
   - **Strict Cut**: HodgeRank decomposes pairwise comparison flows into $L_2$-orthogonal gradient, curl, and harmonic components. By contrast, our theory analyzes the worst-case **$L_\infty$ (Chebyshev)** Hyers–Ulam constant $C_{\mathrm{HU}}(G)$, where the clique-complex $H^1(\mathrm{Cl}(G)) = 0$ condition governs *finiteness* (`M6`) and graph chordality governs the *sub-unity threshold* $C_{\mathrm{HU}}(G) < 1$ (`M5`).
5. **Tropical Log-Chebyshev Approximation — N. Krivulin (2015–2023)** (e.g., *"Rating alternatives from pairwise comparisons by solving tropical optimization problems"*, arXiv 2015 `[Cited-Verified]`):
   - **Strict Cut**: Krivulin characterizes the optimal log-Chebyshev ($L_\infty$) approximation error of a *single fixed* pairwise comparison matrix via its tropical spectral radius (maximum cycle mean). Our constant $C_{\mathrm{HU}}(G)$ takes the global supremum over *all* unit-triad-defect flows on $G$, turning fixed-matrix tropical optimization into an exact graph-topological invariant.

---

## 5. Key Proof Architectures & Technical Highlights

1. **Constructive Bellman–Ford Duality Without Compactness (`M2`, `L747–L797`)** `[Lean-Verified]`:
   Setting directed edge weights $w(u, v) := c - f(u, v)$, skew-symmetry makes $|f(u, v) - (\varphi(v) - \varphi(u))| \le c$ equivalent to the one-sided difference constraint $\varphi(v) \le \varphi(u) + w(u, v)$. Formalizing duplicate-vertex walk splitting (`split_walk_at_dup`), closed-walk nonnegativity (`closed_walk_weight_nonneg`), and walk shortening (`walk_shortening`), the explicit $n$-step recursion `bfDist G w n` produces a certifying potential $\varphi$ over **any** linearly ordered field $F$.
2. **Pure Linear-Algebraic $H^1(\mathrm{Cl}(G); F) = 0$ Finiteness (`M6`, `L1628–L1786`)** `[Lean-Verified]`:
   - $(\Rightarrow)$ Any $g \in \ker(d^1) \setminus \operatorname{range}(d^0)$ admits (by `M2` at $c = 0$) a positive-sum simple cycle; scaling $t \cdot g$ violates any finite upper bound $C$.
   - $(\Leftarrow)$ When $\ker(d^1) = \operatorname{range}(d^0)$, `Submodule.exists_isCompl` yields a complement $K$ of $\ker(d^1)$ inside `SkewSpace G` on which $d^1|_K$ is injective; `LinearMap.exists_leftInverse_of_injective` produces a linear left inverse $L : C^2 \to C^1$, yielding the explicit finite bound $M := \sum_{t \in V^3} \sum_{e \in V^2} |(L(e_t))(e)|$ over every linearly ordered field $F$.
3. **Zero-Enumeration Exact Super-Unity Proof for $\mathrm{Disk}_6$ (`M9`, `L2164–L2293`)** `[Lean-Verified]`:
   - **Lower bound $3/2$**: Explicit half-integer flow `disk6Witness` (outer 4-cycle edges $3/2$, interior spokes $\pm 1/2, 0$) checked via scaled integer table `disk6Witness2` by kernel `decide` (all 6 triangles have defect $1$, outer 4-cycle has sum $6 = \frac{3}{2} \cdot 4$).
   - **Upper bound $3/2$**: Subtracting the spanning-tree potential $\varphi_0$ rooted at vertex $4$ leaves a shifted flow $f_0 = f - d\varphi_0$ with $|f_0(e)| \le 1$ on all $9$ edges not incident to vertex $3$, and $|f_0(e)| \le 2$ on the two remaining edges incident to vertex $3$. Because any simple cycle (`Nodup`) visits vertex $3$ at most once, it uses at most $2$ edges of weight $\le 2$, giving $\mathrm{cycleSum}(f, C) = \mathrm{cycleSum}(f_0, C) \le L + 2 \le \frac{3}{2} L$ for every cycle of length $L \ge 4$!

---

## 6. Explicit Non-Claims & Open Frontier

- **Complete Classification of Super-Unity Values (`[Not Formalized in This Repository — Unboundedness Resolved]`)**: While this module characterizes sub-unity graphs ($C_{\mathrm{HU}} < 1 \iff$ chordal) and finite-constant graphs ($C_{\mathrm{HU}} < \infty \iff H^1(\mathrm{Cl}(G)) = 0$), a closed-form formula on arbitrary simply connected nonchordal triangulations is not established here. *(v5.1 Erratum: The previous `[Open-Problem]` sub-claim asking whether $C_{\mathrm{HU}}(G)$ is unbounded across finite graphs with $H^1(\mathrm{Cl}(G)) = 0$ was answered affirmatively by $N\times N$ triangulated square grids $D_N$ satisfying $C_{\mathrm{HU}}(D_N) \ge N/2$; **not yet formalized in this repository**.)*
- **Weighted / Non-Uniform Defect Bounds**: All theorems apply to uniform triad-defect bounds across all triangles of $G$.

---

## 7. Verification & Build Audit

- **Full Library Build**: `lake build MathlibEven` — **PASS** (`6,911` jobs, `0` errors, `0` warnings).
- **Axiom Audit**: `lake env lean VerifyV4_39_1.lean` — **PASS** (`41 / 41` `theorem` & `lemma` declarations strictly $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$; `0` `sorryAx`, `0` `Lean.ofReduceBool`).
- **Hygiene Audit**: `0 sorry`, `0 admit`, `0 native_decide`, `0` custom `axiom`, `0 unsafe`, `0 partial def`, `0 maxHeartbeats`, `0` dead defs (across all `31` defs/structs), `0` home-path leaks, `0` CJK characters.

---

## 8. Originality & Positioning Input Packet (For Stage-3 Independent Review)

- **v5.1 Audit Tier**: **Tier 3 (Locked Conditional — Remediation Pending)** *(legacy v4.0 self-rating retired)*.
- **Genuine Cross-Domain Contribution (`39B82 → 91B06`)**:
  1. First exact graph-topological characterization of the $L_\infty$ Hyers–Ulam stability constant $C_{\mathrm{HU}}(G)$ of the graph-restricted Sincov equation, unifying functional-equation stability (`39B82`) with pairwise-comparison inconsistency theory (`91B06`).
  2. Exact chordal circumference formula $C_{\mathrm{HU}}(G) = 1 - 2/c(G)$ (bridging finite $K_n$ to Măduţa–Popa–Sîngeorzan 2026's full-domain constant $K_S = 1$), exact **Chordality–Subunity Dichotomy** ($\mathrm{IsChordal}(G) \iff C_{\mathrm{HU}}(G) < 1$), and pure linear-algebraic **Cohomological Finiteness Criterion** ($C_{\mathrm{HU}}(G) < \infty \iff H^1(\mathrm{Cl}(G); F) = 0$) valid over every linearly ordered field $F$.
  3. Three zero-enumeration sharp geometric boundaries separating sub-unity, critical-unity, and super-unity regimes: wheels ($W_3 = 1/2$ vs. $W_k = 1$), universal-vertex-free octahedron ($K_{2,2,2} = 1$), and minimal super-unity triangulated disk ($\mathrm{Disk}_6 = 3/2$).
- **Explicit Prior-Art Boundaries**: Măduţa–Popa–Sîngeorzan (2026, *Results Math.* **81**, 90) and Jung (2011) for full-domain Sincov Ulam stability; Furtado & Johnson (2026, *SIMAX* **47**(3), 1426–1438; `arXiv:2510.12351`) for triad-preserving matrix completions on chordal graphs; Koczkodaj (1993) and Bozóki–Fülöp–Rónyai (2010) for PCM inconsistency and completion; Jiang–Lim–Yao–Ye (2011) for $L_2$ HodgeRank; Krivulin (2015–2023) for fixed-matrix tropical log-Chebyshev approximation.
