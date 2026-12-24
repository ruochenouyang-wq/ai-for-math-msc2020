# Deep Dive v5.1 (Mathlib-Native): Hyers–Ulam Stability of Sincov's Functional Equation on Graphs

> [!WARNING]
> **v5.1 Independent Audit Status & Errata Notice (`2026-12-23`) — Case `39-1` (`39B82 → 91B06`)**
> - **Current Audit Tier / Status**: **Tier 3 (Locked Conditional — Remediation Pending)** *(All tiers are conditional on formal and documentation remediation; legacy `v4.0` review reports and self-ratings have been retired and removed from this repository.)*
> - **Audit Summary & Known Errata**: **v5.1 errata**: Locked at **Tier 3** (auto-downgraded under v5.1 non-double-counting; `M1–M2` overlap classical Bellman–Ford / Karp 1978 / Butkovič 2010 / Krivulin 2015–2023 tropical cycle-mean duality and `M6` is standard finite-dimensional linear algebra); synced at `2,929` LOC / `53/53` `VerifyV4` (including `M11` triangulated-grid unboundedness $C_{\mathrm{HU}}(D_N)\ge N/2$); missing closer prior art including Gershuni (`2612.11522`), Dolha–Popa–Rus–Todea (`2612.04404`), Chambers–Dotterrer–Manin–Weinberger (2018), Dirac (1961), Elsner–van den Driessche (2004), and Lim (2020); correctness/prose remediation pending. **Prior art**: Sincov (1903), Dirac (1961), Karp (1978), Schrijver (2003), Butkovič (2010), Krivulin (2015–2023), Măduţa–Popa–Sîngeorzan (2026), Furtado–Johnson (2026). **Formalized scope**: Graph Sincov Hyers–Ulam stability, chordality–subunity dichotomy, staircase witness, and $N\times N$ triangulated-grid unboundedness (`M11`).

- **Case ID / Track**: `R23` — Case `39-1` (Even Track, v5.1 Rule L Remediation)
- **MSC2020 Bridge**: `39B82` (Stability, separation, extension, and related topics for functional equations) $\to$ `91B06` (Decision theory: pairwise comparison matrices and triad inconsistency)
- **Formalization Module**: `MathlibEven/V4/SincovStabilityChordal.lean` (`2,929` lines; `53` public `theorem`/`lemma` declarations; `38` definitions/structures with `0` dead defs; `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms, `0` warnings)
- **Axiom Audit Script**: `VerifyV4_39_1.lean` (`53 / 53` declarations audited via `#print axioms`; every single declaration strictly $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$)
- **Toolchain**: Lean `v4.37.0-rc1` + Mathlib `v4.37.0-rc1` (`module` + `public import` + `@[expose] public section`)
- **Tier**: Tier 3 (Locked Conditional — Remediation Pending) (see v5.1 Audit Notice above). Scope disclosure: explicitly credits **Karp (1978)** / Bellman–Ford / **Butkovič (2010)** / **Krivulin (2015)** tropical cycle-mean duality (`M1`–`M2`), standard finite-dimensional linear algebra (`M6`), and notes adjacency of `M3`/`M5` to **Furtado–Johnson (2026)**; focuses remaining constructions on the universal rational staircase witness (`M4`), the packaged ordered-field Chordality–Subunity transition (`M5`), zero-enumeration boundary separations ($W_k = 1$, $K_{2,2,2} = 1$, $\mathrm{Disk}_6 = 3/2$, `M7`–`M9`), and the explicit $H^1(\mathrm{Cl}(G); F) = 0$ triangulated square grid-disk family proving unboundedness of $C_{\mathrm{HU}}$ among finite graphs with trivial first clique-complex cohomology (`M11`).

---

## 1. Executive Summary & Core Mathematical Bridge

In pairwise-comparison decision theory (`91B06`), a decision-maker provides log-scale preference differences $f(u, v) = -f(v, u)$ (a skew-symmetric 1-cochain $f \in C^1(G; F)$) along the edges of a finite comparison graph $G = (V, E)$ ($|V| = n$). Global consistency corresponds to $f$ being a 0-coboundary $f(u, v) = \varphi(v) - \varphi(u)$ for some global cardinal utility potential $\varphi : V \to F$, which implies the **graph-restricted Sincov functional equation** on every triangle (3-clique) of $G$:
$$f(u, v) + f(v, w) = f(u, w), \qquad \forall \{u, v\}, \{v, w\}, \{u, w\} \in E.$$

In the Hyers–Ulam stability paradigm (`39B82`), suppose the local triad inconsistency on every triangle of $G$ is uniformly bounded by $\delta$:
$$|f(u, v) + f(v, w) - f(u, w)| \le \delta \qquad (\forall \text{ triangles } (u, v, w) \text{ in } G).$$
A constant $C \ge 0$ satisfies `HUUpperBound G C` if every unit-defect skew flow $f$ on $G$ admits a global potential $\varphi : V \to F$ approximating $f$ uniformly on all edges of $G$:
$$|f(u, v) - (\varphi(v) - \varphi(u))| \le C \qquad (\forall \{u, v\} \in E).$$

Our Mathlib-native formalization proves **eleven machine-verified theorem groups (`M1`–`M11`)** — with `M1`–`M9` and the ordered-field part of `M11` holding over **every** linearly ordered field `[Field F] [LinearOrder F] [IsStrictOrderedRing F]` without topological compactness assumptions, and `M10` / `M11` instantiating `huConstReal` via Mathlib's genuine `sInf` on `ℝ`:

1. **Coboundary Cycle-Sum Vanishing & Chebyshev Lower Bound (`M1`)**: `cycleSum_coboundary` proves every coboundary sums to $0$ around every cycle; `coboundary_cycle_sum_and_lower_bound` proves `HasPotentialApprox G f c` forces $|\mathrm{cycleSum}(f, C)| \le |C| \cdot c$ for every simple cycle $C$ in $G$.
2. **Constructive Bellman–Ford Difference-Constraint Duality (`M2`)**: Over every linearly ordered field $F$, `bellman_ford_potential_duality` proves `HasPotentialApprox G f c` holds iff every simple cycle $C$ satisfies $\mathrm{cycleSum}(f, C) \le |C| \cdot c$, proved constructively via $n$-step Bellman–Ford distances `bfDist G w n` and `walk_shortening`.
3. **Chordal Cycle Triangulation & Upper Bounds (`M3`)**: `split_cycle_along_chord`, `chordal_cycle_sum_bound`, and `chordal_cycle_triangulation_and_upper_bound` prove $|\mathrm{cycleSum}(f, C)| \le (|C| - 2)\delta$ on every chordal graph, yielding `HUUpperBound G 0` for forests and $C_{\mathrm{HU}}(G) \le 1 - 2/c(G)$ for chordal graphs of circumference $c(G) \ge 3$.
4. **Universal Staircase Cycle Witness & Exact Chordal Circumference Formula (`M4`)**: For any simple cycle $C$ of length $L \ge 3$ in any graph $G$, the staircase rational flow `witnessCycle` has unit Sincov defect (`witnessCycle_defect_le_one`) and cycle sum $L - 2$ (`witnessCycle_cycleSum`). `universal_cycle_witness_and_chordal_exact_circumference` proves:
   - Exact chordal formula: $C_{\mathrm{HU}}(G) = 1 - 2/c(G)$ for every cyclic chordal graph $G$;
   - Complete-graph corollary: $C_{\mathrm{HU}}(K_n) = (n - 2)/n$ for every $n \ge 3$ (compare the full-domain best Ulam constant $K_S = 1$ of Măduţa–Popa–Sîngeorzan (2026));
   - Forest characterization: $G$ is a forest $\iff \mathrm{HUUpperBound}(G, 0)$.
5. **Nonchordal Unit Lower Bound & Exact Chordality–Subunity Dichotomy (`M5`)**: `cycleIndicator_defect_le_one`, `exists_chordless_cycle_of_not_chordal`, and `nonchordal_unit_lower_bound_and_chordality_subunity_dichotomy` prove every nonchordal graph admits a unit-defect indicator flow with lower bound $1$, establishing:
   $$\mathrm{IsChordal}(G) \iff \exists C < 1,\; \mathrm{HUUpperBound}(G, C).$$
6. **Exact Clique-Complex Cohomological Finiteness Criterion (`M6`)**: Defining `cobdryMap` ($d^0$) and `triadMap` ($d^1$) on `SkewSpace G`, `h1_clique_complex_finiteness_iff` proves over any linearly ordered field $F$:
   $$(\exists C,\; \mathrm{HUUpperBound}(G, C)) \iff \ker(d^1) = \operatorname{range}(d^0),$$
   via Mathlib's `Submodule.exists_isCompl` and `LinearMap.exists_leftInverse_of_injective`.
7. **Universal-Vertex Cone Bound & Exact Wheel-Graph Phase Jump (`M7`)**: `universal_vertex_hu_le_one` proves $C_{\mathrm{HU}}(G) \le 1$ whenever $G$ has a universal vertex; `wheel_exact_threshold_jump` proves $C_{\mathrm{HU}}(W_3) = 1/2$ whereas $C_{\mathrm{HU}}(W_k) = 1$ for every $k \ge 4$.
8. **Universal-Vertex-Free Critical Boundary: Octahedron $K_{2,2,2}$ (`M8`)**: `octahedron_exact_one_without_universal_vertex` proves without cycle enumeration that $K_{2,2,2}$ has no universal vertex and is nonchordal, yet achieves exact $C_{\mathrm{HU}}(K_{2,2,2}) = 1$.
9. **Super-Unity Boundary: 6-Vertex Triangulated Disk $\mathrm{Disk}_6$ (`M9`)**: `disk6_exact_three_halves_superunity_boundary` proves exact $C_{\mathrm{HU}}(\mathrm{Disk}_6) = 3/2 > 1$ via the explicit half-integer flow `disk6Witness` and spanning-tree potential shift without cycle enumeration.
10. **Unbounded $C_4$ Instability & Genuine Mathlib $\mathbb{R}$ `sInf` Instantiation (`M10`)**: `huConstReal_eq_of_exact` and `unbounded_c4_and_real_instantiation` certify $H^1(\mathrm{Cl}(C_4); F) \ne 0$ and $\forall M, \neg \mathrm{HUUpperBound}(C_4, M)$, and instantiate Mathlib's `sInf` (`huConstReal G`) for $K_n$, $W_3$, $W_k$ ($k \ge 4$), $K_{2,2,2}$, $\mathrm{Disk}_6$, and the real Chordality–Subunity Dichotomy.
11. **Unbounded Hyers–Ulam Constants Among Finite $H^1(\mathrm{Cl}(G); F) = 0$ Triangulated Grid Disks (`M11`, v5.1 Addition)**:
    - Constructing the $N \times N$ triangulated square grid disk `gridDisk N` on $(N + 1)^2$ vertices (`N ≥ 1`), `gridDisk_h1_zero` proves constructively via an L-shaped path potential that $\ker(d^1) = \operatorname{range}(d^0)$ ($H^1(\mathrm{Cl}(D_N); F) = 0$) over every field $F$ and every $N \in \mathbb{N}$.
    - Equipping `gridDisk N` with the discrete area 1-cochain `gridDiskAreaFlow N` ($f((x_1, y_1), (x_2, y_2)) = x_1 y_2 - y_1 x_2$), `gridDiskAreaFlow_defect_le_one` proves uniform unit Sincov defect on every triangle, `gridDiskBoundary_isSimpleCycle` proves the outer $4N$-cycle `gridDiskBoundary N` is a simple cycle, and `gridDiskBoundary_area_sum` proves exact boundary sum $2 N^2$.
    - Combining `M1` and `M6`, `gridDisk_h1_zero_and_lower_bound` proves that every `gridDisk N` (`N ≥ 1`) has $H^1 = 0$, admits a finite upper bound, yet forces `C ≥ N / 2` for every valid upper bound `C`; and `gridDisk_h1_zero_unbounded_hu` proves over $\mathbb{R}$ that for every threshold $M : \mathbb{R}$ there exist $n : \mathbb{N}$ and a finite graph $G : \mathrm{SimpleGraph}\ (\mathrm{Fin}\ n)$ (witnessed by `gridDisk N`) with $\ker(d^1) = \operatorname{range}(d^0)$, finite stability constant, and `huConstReal G > M`.

---

## 2. Beginner-Accessible Mathematical & Formalization Glossary

| Concept | Plain-Language Meaning | Literature Entry Point | Formalization / Mathlib Entry Point |
| :--- | :--- | :--- | :--- |
| **Sincov's Functional Equation & Hyers–Ulam Stability** | The cocycle equation $f(x, y) + f(y, z) = f(x, z)$; Hyers–Ulam stability asks whether every $\delta$-approximate solution lies within $C \cdot \delta$ of an exact coboundary $\varphi(y) - \varphi(x)$. | Jung (2011); Măduţa–Popa–Sîngeorzan (2026), *Results Math.* **81**, 90 | `IsSkew`, `HasSincovDefect`, `HasPotentialApprox`, `HUUpperBound` |
| **Koczkodaj Triad Inconsistency (PCM)** | Measuring inconsistency of pairwise comparisons by the worst deviation across triangles $(u, v, w)$. | Koczkodaj (1993), *Math. Comput. Modelling* **18**(7), 79–84; Bozóki–Fülöp–Rónyai (2010) | `HasSincovDefect G f δ` |
| **Chordal Graph & Circumference $c(G)$** | A graph where every cycle of length $\ge 4$ has a chord; $c(G)$ is the length of the longest simple cycle. | Golumbic (1980), *Algorithmic Graph Theory and Perfect Graphs*; Furtado & Johnson (2026) | Mathlib `SimpleGraph (Fin n)`; `IsChordal`, `CyclicClose`, `HasCircumference`, `IsSimpleCycle` |
| **Difference Constraints & Bellman–Ford Duality** | A system $\varphi(v) - \varphi(u) \le w(u, v)$ has a solution iff the directed graph has no negative-weight simple cycle, solved constructively by $n$-step shortest paths. | Karp (1978); Butkovič (2010); Krivulin (2015–2023) | `bfDist`, `walk_shortening`, `bellman_ford_potential_duality` |
| **Clique-Complex 1st Cohomology $H^1(\mathrm{Cl}(G); F)$** | Quotient $\ker(d^1) / \operatorname{range}(d^0)$ of locally triangle-consistent skew flows modulo global potential differences. | Jiang–Lim–Yao–Ye (2011), *Math. Program.* **127**(1), 203–244 | Mathlib `Submodule`, `LinearMap`, `Submodule.exists_isCompl`, `LinearMap.exists_leftInverse_of_injective`; `SkewSpace`, `cobdryMap`, `triadMap`, `h1_clique_complex_finiteness_iff` |
| **Wheel $W_k$, Octahedron $K_{2,2,2}$, $\mathrm{Disk}_6$, and Grid Disk $D_N$** | Finite simple graphs exhibiting critical ($W_k, K_{2,2,2} = 1$), super-unity ($\mathrm{Disk}_6 = 3/2$), and unboundedly large ($D_N \ge N/2$ with $H^1 = 0$) stability constants. | Combinatorial topology & graph theory | `wheelGraph`, `octaGraph`, `disk6Graph`, `gridDisk`, `gridDiskAreaFlow`, `gridDiskBoundary` |
| **Real `sInf` Stability Constant `huConstReal`** | Exact infimum in $\mathbb{R}$ of all valid Hyers–Ulam upper bounds $C \ge 0$ for a finite simple graph $G$ (note: evaluates to `0` via `Real.sInf ∅` when `¬ ∃ C, HUUpperBound G C`, so it is used alongside a finiteness witness). | Mathlib `Order.ConditionallyCompleteLattice` | Mathlib `sInf` on `ℝ`; `huConstReal`, `huConstReal_eq_of_exact`, `unbounded_c4_and_real_instantiation`, `gridDisk_h1_zero_unbounded_hu` |

---

## 3. Exact 1-to-1 Verification Map (`M1`–`M11`)

Every declaration below resides in `MathlibEven/V4/SincovStabilityChordal.lean` (`2,929` lines), compiles cleanly under `lake build MathlibEven` (`0` errors, `0` warnings), and is audited in `VerifyV4_39_1.lean` (`53 / 53` declarations strictly $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$).

| Req | Lean 4 Declarations (`SincovStabilityChordal.*`) | Exact Line Ranges | Verified Result | Provenance |
| :---: | :--- | :---: | :--- | :---: |
| **M1** | `cycleSum_coboundary`, `coboundary_cycle_sum_and_lower_bound` | `L132–L141`, `L251–L271` | Every coboundary sums to $0$ around every cycle; `HasPotentialApprox G f c` implies $|\mathrm{cycleSum}(f, C)| \le |C| \cdot c$ for every simple cycle $C$. | `[L]` |
| **M2** | `walk_shortening`, `bellman_ford_potential_duality` | `L572–L590`, `L749–L799` | Constructive Bellman–Ford difference-constraint duality over arbitrary `[Field F] [LinearOrder F] [IsStrictOrderedRing F]`: `HasPotentialApprox G f c ↔ ∀ C, cycleSum f C ≤ |C| * c`. | `[L]` |
| **M3** | `split_cycle_along_chord`, `chordal_cycle_sum_bound`, `chordal_cycle_triangulation_and_upper_bound` | `L826–L992`, `L996–L1056`, `L1063–L1095` | Chordal cycle triangulation bound $|\mathrm{cycleSum}(f, C)| \le (|C| - 2)\delta$; forests satisfy `HUUpperBound G 0`; chordal graphs of circumference $c \ge 3$ satisfy $C_{\mathrm{HU}}(G) \le 1 - 2/c$. | `[L]` |
| **M4** | `witnessCycle_defect_le_one`, `witnessCycle_cycleSum`, `universal_cycle_witness_and_chordal_exact_circumference` | `L1139–L1205`, `L1207–L1240`, `L1250–L1325` | Universal staircase rational cycle witness $f_C$; exact chordal circumference formula $C_{\mathrm{HU}}(G) = 1 - 2/c(G)$; complete-graph corollary $C_{\mathrm{HU}}(K_n) = (n-2)/n$; forest $\iff \mathrm{HUUpperBound}(G, 0)$. | `[L]` |
| **M5** | `cycleIndicator_defect_le_one`, `exists_chordless_cycle_of_not_chordal`, `nonchordal_unit_lower_bound_and_chordality_subunity_dichotomy` | `L1377–L1459`, `L1481–L1488`, `L1494–L1545` | Chordless-cycle indicator flow gives lower bound $1$ on every nonchordal graph; exact Chordality–Subunity Dichotomy: `IsChordal G ↔ ∃ C < 1, HUUpperBound G C`. | `[L]` |
| **M6** | `range_cobdry_le_ker_triad`, `h1_clique_complex_finiteness_iff` | `L1599–L1611`, `L1630–L1788` | Exact Cohomological Finiteness Criterion: `(∃ C, HUUpperBound G C) ↔ ker(d¹) = range(d⁰)` via `Submodule.exists_isCompl` and `LinearMap.exists_leftInverse_of_injective`. | `[L]` |
| **M7** | `universal_vertex_hu_le_one`, `wheel_exact_threshold_jump` | `L1796–L1817`, `L1840–L1898` | Universal-vertex cone bound $C_{\mathrm{HU}}(G) \le 1$; exact wheel-graph phase jump $C_{\mathrm{HU}}(W_3) = 1/2$ vs. $C_{\mathrm{HU}}(W_k) = 1$ ($\forall k \ge 4$). | `[L]` |
| **M8** | `octahedron_exact_one_without_universal_vertex` | `L1918–L2111` | Universal-vertex-free, nonchordal octahedron $K_{2,2,2}$ satisfies exact $C_{\mathrm{HU}}(K_{2,2,2}) = 1$ via structural cycle decomposition. | `[L]` |
| **M9** | `disk6_exact_three_halves_superunity_boundary` | `L2164–L2293` | 6-vertex triangulated disk $\mathrm{Disk}_6$ satisfies exact $C_{\mathrm{HU}}(\mathrm{Disk}_6) = 3/2$ (structural lower & upper bounds, zero cycle enumeration). | `[L]` |
| **M10** | `huConstReal_eq_of_exact`, `unbounded_c4_and_real_instantiation` | `L2312–L2323`, `L2337–L2420` | Unbounded $C_4$ ($H^1 \ne 0$); Mathlib `ℝ` `sInf` (`huConstReal`) exact evaluations for $K_n$, $W_3$, $W_k$, $K_{2,2,2}$, $\mathrm{Disk}_6$, and real dichotomy. | `[L]` |
| **M11** | `gridDisk_h1_zero`, `gridDiskAreaFlow_defect_le_one`, `gridDiskBoundary_isSimpleCycle`, `gridDiskBoundary_area_sum`, `gridDisk_h1_zero_and_lower_bound`, `gridDisk_h1_zero_unbounded_hu` | `L2493–L2629`, `L2640–L2678`, `L2690–L2750`, `L2752–L2855`, `L2857–L2886`, `L2898–L2929` | $N \times N$ triangulated grid disks `gridDisk N` satisfy $H^1(\mathrm{Cl}(D_N); F) = 0$ and finite $C_{\mathrm{HU}}$, yet the discrete area flow (`defect ≤ 1`, boundary sum $2N^2$ on a $4N$-cycle) forces $C_{\mathrm{HU}}(D_N) \ge N / 2$ and unbounded `huConstReal (gridDisk N) > M` over $\mathbb{R}$. | `[L]` |

---

## 4. Literature Attribution & Prior-Art Boundaries

1. **Inhomogeneous Sincov Equation & Full-Domain Ulam Stability — A. Măduţa, D. Popa, & A.-M. Sîngeorzan (2026), *"On the Inhomogeneous Sincov's Equation"*, *Results in Mathematics* **81**, 90 (2026), DOI `10.1007/s00025-026-02654-z`**, **R. Dolha, D. Popa, M. Rus, & C.-C. Todea (`arXiv:2612.04404`)** (adjacent full-domain homological-algebra Ulam stability), and **S.-M. Jung (2011), *Hyers–Ulam–Rassias Stability of Functional Equations in Nonlinear Analysis*, Springer**:
   - Măduţa, Popa, and Sîngeorzan (2026) characterize existence and Ulam stability for the inhomogeneous Sincov equation on full product domains $S \times S$, establishing best Ulam constant $K_S = 1$ on full infinite product domains.
   - **Boundary**: Their work operates on full domains without graph restriction $E \subsetneq V \times V$, clique-complex cohomology $H^1(\mathrm{Cl}(G))$, chordality threshold, or triangulated grid disks. Our finite complete-graph formula `universal_cycle_witness_and_chordal_exact_circumference` (`M4`) evaluates $C_{\mathrm{HU}}(K_n) = (n - 2)/n$ for every $n \ge 3$.
2. **Triad-Inconsistency-Preserving Completions on Chordal Graphs — S. Furtado & C. R. Johnson (2026), *"Completions of Partial Pairwise Comparison Data that Minimize the Triad Measure of Inconsistency"*, *SIAM Journal on Matrix Analysis and Applications* **47**(3), 1426–1438 (`arXiv:2510.12351`, 2025)**:
   - **Boundary**: Furtado & Johnson study missing-entry matrix completion preserving maximum triad inconsistency on chordal graphs; `M3` and `M5` are closely adjacent to their chordal triangulation structure, packaged here as the ordered-field Chordality–Subunity equivalence alongside `M4`, `M7`–`M9`, and `M11`.
3. **Koczkodaj Inconsistency Index & Incomplete PCM Completions — W. W. Koczkodaj (1993), *Mathematical and Computer Modelling* **18**(7), 79–84; S. Bozóki, J. Fülöp, & L. Rónyai (2010), *Mathematical and Computer Modelling* **52**(1–2), 318–333**:
   - **Boundary**: Koczkodaj introduced the local triad inconsistency index; Bozóki–Fülöp–Rónyai characterized unique optimal completions under EM/LLSM weighting rather than the worst-case $L_\infty$ graph stability constant $C_{\mathrm{HU}}(G)$.
4. **Combinatorial HodgeRank ($L_2$) — X. Jiang, L.-H. Lim, Y. Yao, & Y. Ye (2011), *"Statistical ranking and combinatorial Hodge theory"*, *Mathematical Programming* **127**(1), 203–244**:
   - **Boundary**: HodgeRank develops $L_2$-orthogonal gradient/curl/harmonic decompositions; our formalization analyzes the worst-case $L_\infty$ (Chebyshev) stability constant $C_{\mathrm{HU}}(G)$.
5. **Tropical Cycle-Mean Duality & Difference Constraints (`M1`–`M2`) — R. M. Karp (1978), *Discrete Mathematics* **23**(3), 309–311; P. Butkovič (2010), *Max-linear Systems: Theory and Algorithms*, Springer; N. Krivulin (2015–2023)**:
   - **Explicit Credit & Boundary**: `M1`–`M2` (difference-constraint potential duality and Bellman–Ford cycle-mean characterization) are directly credited to Karp (1978) / Bellman–Ford / Butkovič (2010) / Krivulin (2015), formalized constructively over arbitrary ordered fields. In addition, `M6` ($\ker(d^1) = \operatorname{range}(d^0) \iff$ boundedness) is standard finite-dimensional linear algebra.

---

## 5. Key Proof Architectures & Technical Highlights

1. **Constructive Bellman–Ford Duality Without Compactness (`bellman_ford_potential_duality`, `L749–L799`)**:
   Setting $w(u, v) := c + f(u, v)$, skew-symmetry makes $|f(u, v) - (\varphi(v) - \varphi(u))| \le c$ equivalent to $\varphi(v) \le \varphi(u) + w(u, v)$. Duplicate-vertex walk splitting (`split_walk_at_dup`), closed-walk nonnegativity (`closed_walk_weight_nonneg`), and `walk_shortening` turn `bfDist G w n` into a certifying potential $\varphi$ over any linearly ordered field $F$.
2. **Pure Linear-Algebraic $H^1(\mathrm{Cl}(G); F) = 0$ Finiteness (`h1_clique_complex_finiteness_iff`, `L1630–L1788`)**:
   $(\Rightarrow)$ Any $g \in \ker(d^1) \setminus \operatorname{range}(d^0)$ admits (by `M2` at $c = 0$) a positive-sum simple cycle; scaling violates any finite upper bound $C$. $(\Leftarrow)$ When $\ker(d^1) = \operatorname{range}(d^0)$, `Submodule.exists_isCompl` and `LinearMap.exists_leftInverse_of_injective` construct a linear left inverse $L$ yielding the explicit finite bound $M := \sum_{t, e} |(L(e_t))(e)|$.
3. **Zero-Enumeration Super-Unity Proof for $\mathrm{Disk}_6$ (`disk6_exact_three_halves_superunity_boundary`, `L2164–L2293`)**:
   - Lower bound $3/2$: explicit half-integer flow `disk6Witness` verified via scaled integer table `disk6Witness2` by kernel `decide` (defect $\le 1$ on all triangles, outer 4-cycle sum $= 6$).
   - Upper bound $3/2$: subtracting the spanning-tree potential rooted at vertex $4$ leaves $|f_0(e)| \le 1$ on all edges not incident to vertex $3$ and $|f_0(e)| \le 2$ on the two remaining edges incident to vertex $3$, yielding $\mathrm{cycleSum}(f, C) \le L + 2 \le \frac{3}{2} L$ for every simple cycle of length $L \ge 4$.
4. **Discrete Green's Theorem on Triangulated Grid Disks (`gridDisk_h1_zero_unbounded_hu`, `L2898–L2929`)**:
   - `gridDisk_h1_zero` integrates any $g \in \ker(d^1)$ along the L-shaped path $(0,0) \to (x,0) \to (x,y)$ by induction on $y$ using the two triangles in each unit square, proving $H^1(\mathrm{Cl}(D_N); F) = 0$.
   - `gridDiskAreaFlow` assigns $f((x_1, y_1), (x_2, y_2)) = x_1 y_2 - y_1 x_2$; its triad defect on any triangle $(u, v, w)$ equals $(x_v - x_u)(y_w - y_u) - (y_v - y_u)(x_w - x_u) \in \{-1, 0, 1\}$ (`gridDiskAreaFlow_defect_le_one`), while its sum around the $4N$-vertex boundary cycle `gridDiskBoundary N` equals $2N^2$ (`gridDiskBoundary_area_sum`), forcing $C_{\mathrm{HU}}(D_N) \ge 2N^2 / (4N) = N / 2$.

---

## 6. Explicit Scope Boundaries & Non-Claims

- **General Closed-Form Formula on Arbitrary $H^1(\mathrm{Cl}(G); F) = 0$ Graphs**: While `M11` proves that $C_{\mathrm{HU}}(G)$ is unbounded across finite graphs with $H^1(\mathrm{Cl}(G); F) = 0$ (via `gridDisk_h1_zero_unbounded_hu`, witnessed by triangulated square grid graphs `gridDisk N`), this work neither proves nor refutes a general closed-form combinatorial formula for $C_{\mathrm{HU}}(G)$ on arbitrary nonchordal graphs with trivial first clique-complex cohomology $H^1(\mathrm{Cl}(G); F) = 0$.
- **Weighted / Non-Uniform Defect Bounds**: All theorems apply to uniform triad-defect bounds across all triangles of $G$; this work neither proves nor refutes weighted or non-uniform defect generalizations.

---

## 7. Verification & Build Audit

- **Module Build**: `lake build MathlibEven.V4.SincovStabilityChordal` — **PASS** (`0` errors, `0` warnings).
- **Axiom Audit**: `lake env lean VerifyV4_39_1.lean` — **PASS** (`53 / 53` `theorem`/`lemma` declarations strictly $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$; `0` `sorryAx`, `0` `Lean.ofReduceBool`).
- **Hygiene Audit**: `0 sorry`, `0 admit`, `0 native_decide`, `0` custom `axiom`, `0 unsafe`, `0 partial def`, `0 maxHeartbeats`, `0` dead defs (across all `38` defs/structs), `0` home-path leaks, `0` CJK characters.

---

## 8. v5.1 Compliance: Author Claim Table & Closest-Known-Theorem Declaration

### 8.1 Author Claim Table

| ID | Claim Summary & Document Location | Provenance | Lean Declaration (`SincovStabilityChordal.*`) | Lean Scope |
| :---: | :--- | :---: | :--- | :---: |
| `C1` | Coboundary cycle-sum vanishing & Chebyshev lower bound $\|\mathrm{cycleSum}(f, C)\| \le \|C\| \cdot c$ (§1, §3 `M1`) | `[L]` | `coboundary_cycle_sum_and_lower_bound` (`L251–L271`) | `Universal` |
| `C2` | Constructive Bellman–Ford potential duality over arbitrary ordered fields (§1, §3 `M2`, §5) | `[L]` | `bellman_ford_potential_duality` (`L749–L799`) | `Universal` |
| `C3` | Chordal cycle triangulation bound $\|\mathrm{cycleSum}(f, C)\| \le (\|C\| - 2)\delta$ & upper bound $1 - 2/c(G)$ (§1, §3 `M3`) | `[L]` | `chordal_cycle_triangulation_and_upper_bound` (`L1063–L1095`) | `Universal` |
| `C4` | Universal staircase rational cycle witness achieving $C_{\mathrm{HU}}(G) = 1 - 2/c(G)$ and $C_{\mathrm{HU}}(K_n) = (n - 2)/n$ (§1, §3 `M4`) | `[L]` | `universal_cycle_witness_and_chordal_exact_circumference` (`L1250–L1325`) | `Universal` |
| `C5` | Nonchordal unit lower bound & ordered-field Chordality–Subunity dichotomy $\mathrm{IsChordal}(G) \iff \exists C < 1, \mathrm{HUUpperBound}(G, C)$ (§1, §3 `M5`) | `[L]` | `nonchordal_unit_lower_bound_and_chordality_subunity_dichotomy` (`L1494–L1545`) | `Universal` |
| `C6` | Clique-complex $H^1(\mathrm{Cl}(G); F) = 0 \iff \exists C, \mathrm{HUUpperBound}(G, C)$ (§1, §3 `M6`, §5) | `[L]` | `h1_clique_complex_finiteness_iff` (`L1630–L1788`) | `Universal` |
| `C7` | Universal-vertex cone bound $\le 1$ & wheel-graph threshold $W_3 = 1/2$ vs. $W_k = 1$ ($k \ge 4$) (§1, §3 `M7`) | `[L]` | `universal_vertex_hu_le_one` (`L1796–L1817`), `wheel_exact_threshold_jump` (`L1840–L1898`) | `Universal` / `Single-Instance` / `Parametric` (`k ≥ 4`) |
| `C8` | Universal-vertex-free octahedron $C_{\mathrm{HU}}(K_{2,2,2}) = 1$ (§1, §3 `M8`) | `[L]` | `octahedron_exact_one_without_universal_vertex` (`L1918–L2111`) | `Single-Instance` |
| `C9` | 6-vertex triangulated disk $C_{\mathrm{HU}}(\mathrm{Disk}_6) = 3/2$ (§1, §3 `M9`, §5) | `[L]` | `disk6_exact_three_halves_superunity_boundary` (`L2164–L2293`) | `Single-Instance` |
| `C10` | Unbounded $C_4$ instability & Mathlib `ℝ` `sInf` instantiation (`huConstReal`) (§1, §3 `M10`) | `[L]` | `huConstReal` (`L2308–L2309`), `unbounded_c4_and_real_instantiation` (`L2337–L2420`) | `Parametric` / `Single-Instance` |
| `C11` | Triangulated $N \times N$ grid disks `gridDisk N` satisfy $H^1 = 0$, finite $C_{\mathrm{HU}}$, $C_{\mathrm{HU}}(D_N) \ge N/2$, and unbounded `huConstReal (gridDisk N) > M` over $\mathbb{R}$ (§1, §3 `M11`, §5) | `[L]` | `gridDisk_h1_zero` (`L2493–L2629`), `gridDisk_h1_zero_and_lower_bound` (`L2857–L2886`), `gridDisk_h1_zero_unbounded_hu` (`L2898–L2929`) | `Parametric` (`N ≥ 1`) |

### 8.2 Closest-Known-Theorem Declaration

| Claim ID | Closest Known Theorem & Citation | Est. Derivation Length | Honest Separation / Overlap Note |
| :---: | :--- | :---: | :--- |
| `C1`–`C2` | Karp (1978), *Discrete Math.* **23**(3), 309–311; Butkovič (2010); Krivulin (2015) | `0–2 lines` (direct formalization) | Classical Bellman–Ford / tropical maximum cycle-mean duality formalized over arbitrary ordered fields. |
| `C3`, `C5` | Furtado & Johnson (2026), *SIMAX* **47**(3), 1426–1438 (`arXiv:2510.12351`); Golumbic (1980) | `3–6 lines` (triangulation induction + chordless cycle indicator) | Closely adjacent to Furtado–Johnson's chordal triad-preserving completion; packaged here as the ordered-field Chordality–Subunity equivalence. |
| `C4` | Măduţa, Popa & Sîngeorzan (2026), *Results Math.* **81**, 90 (full-domain $K_S = 1$) | `>5 lines` (explicit universal staircase construction matching triangulation upper bound) | Finite-graph staircase witness achieving exact $1 - 2/c(G)$ and $(n - 2)/n$ for arbitrary chordal graphs. |
| `C6` | Standard finite-dimensional linear algebra (left inverse of injective linear map on a quotient complement) | `3–5 lines` | Standard linear algebra applied to finite clique-complex 1-cochains over arbitrary ordered fields. |
| `C7`–`C11` | Combinatorial graph-boundary constructions and discrete Green's-theorem isoperimetric ratio on triangulated grid disks | `>5 lines` (zero-enumeration structural cycle decompositions + $H^1 = 0$ grid disk area flow) | Scoped boundary separations and $H^1 = 0$ unboundedness proof (v5.1 audit status: Tier 3 (Locked Conditional — Remediation Pending)). |
