# Independent Peer-AI Stage-3 Acceptance Review — Case `93-2` (`R15`, Odd Track)

- **Case ID / Title**: `93-2` (`R15`) — *Krylov-Orbit Binary Controllability Horizon and Super-Davenport Phase Transition*
- **MSC2020 Cross-Domain Bridge**: `93B05` (Controllability of linear systems over finite fields) $\longrightarrow$ `11B13` (Additive combinatorics: Kneser stabilizer bounds, Davenport constant, and cyclic-translate subset sums)
- **Authoring Track**: R&D Window #1 (`mathlib_project`, Odd Track)
- **Reviewed Artifacts**:
  - Formal Lean 4 + Mathlib module: `mathlib_project/MathlibProject/V4/BinaryKrylovHorizon.lean` (`2,862` lines, `62` live top-level declarations: `10` main theorems + `19` supporting lemmas + `33` definitions/abbreviations/instances)
  - Exhaustive axiom audit harness: `mathlib_project/VerifyV4_93_2.lean` (`48` lines, `29 / 29` theorem/lemma declarations audited)
  - Deep dive report: `mathlib_project/deep_dives_v4/deep_dive_v4_93_2_binary_krylov_horizon.md` (`169` lines; verified byte-identical to `workspace/deep_dives/deep_dive_93_2_binary_krylov_horizon.md`)
- **Governing Standard**: `project-summary/04_originality_and_review_standard_v4.md` (Lean `v4.37.0-rc1` + native Mathlib4, isolated clean `/tmp` build, 100% `#print axioms` audit, live 3-dimensional originality verification)
- **Review Date**: `2026-12-01`
- **Final Stage-3 Verdict**: **PASS — Tier 1 Verified Flagship Original**

---

## 1. Executive Summary of Verdict

Case `93-2` (`R15`) passes **Gate 1 (`10 / 10` mandatory checklist items complete)**, **Gate 2 (isolated clean `/tmp` build of `4,062` jobs in `6.0s` with `0` errors and `0` warnings; `29 / 29` theorem/lemma declarations strictly $\subseteq$ `[propext, Classical.choice, Quot.sound]` with zero `Lean.ofReduceBool` or compiler trust; `0` forbidden tokens, `0` dead definitions, `0` CJK characters, `0` local home-directory path leaks; 100% verified `#L` anchors; and independent Python verification of every concrete classification and witness)**, and the **Live 3-Dimensional Originality Audit**.

The formalization uncovers and machine-verifies a sharp cross-domain phase transition linking finite-field control theory (`93B05`) to finite-group additive combinatorics (`11B13`). Classical finite-field controllability (Sundaram & Hadjicostis 2013; Rosenthal, Schumacher & York 1996) uses unconstrained inputs $u_k \in \mathbb{F}_p$, where Kalman controllability alone guarantees $n$-step reachability regardless of whether $A$ is singular; classical Boolean control networks (Cheng & Qi 2009/2010) work over $\mathbb{F}_2$ where $\{0, 1\} = \mathbb{F}_2$; and classical real positive-input controllability (Brammer 1972; Saperstone & Yorke 1971) relies on real convex cones. Restricting single-input discrete-time systems over odd prime fields $\mathbb{F}_p$ ($p \ge 3$) to binary switching $u_k \in \{0, 1\}$ replaces linear subspaces with Krylov-orbit binary sumsets $R_T(A, b) = \sum_{j < T} \{0, A^j b\}$, producing five genuinely original, tightly integrated theorems:
1. **Universal odd-prime invertibility dichotomy** (`M2`): singular controllable systems are permanently trapped in two parallel hyperplanes ($|R_T| \le 2 p^{n-1} < p^n$ for all $T$), while every invertible controllable pair reaches $\mathbb{F}_p^n$ in finite time;
2. **Dyson-free iterated binary Kneser–stabilizer inequality & period-free global Krylov upper bound** (`M3`): $k n \ge p^n - 1 \implies R_{kn}(A, b) = \mathbb{F}_p^n$, eliminating all dependence on the multiplicative order $P$ of $A$;
3. **Explicit super-Davenport companion family & exact horizon theorem** (`M4`, `M5`, `M6`): for every odd prime $p \ge 3$ and every $d \ge 2$ ($n = d + 1$), the companion matrix of $(t - 1)(t^d - 1)$ has exact minimal period $p d$, exact missed set $\{(-y, 0, \dots, 0, y) : y \in \mathbb{F}_p^\times\}$ of cardinality $p - 1$ at $T = p d$ (via odd-prime half-sum parity $\sum_{q \in \mathbb{F}_p} q = 0$ and cyclic-translate subset-sum surjectivity), and exact binary controllability horizon $T^* = p(n - 1) + 1$, exceeding the Olson–Davenport benchmark $n(p - 1)$ (`M7`) by the unbounded linear excess $n - p + 1$ for every $n \ge p$;
4. **Pure in-kernel sound-and-complete DP classifications** (`M8`): certifying the exceptional minimax horizon $M(2, 3) = 5 > 4$ across all `6` nonsingular quadratics over $\mathbb{F}_3^2$, the exact minimax horizon $M(3, 3) = 7 > 6$ across all `18` nonsingular cubics over $\mathbb{F}_3^3$, and concrete higher-prime super-Davenport witnesses at $(5, 5)$, $(6, 5)$, and $(7, 7)$;
5. **Three universal sharp failure boundaries** (`M9`): singular shift $J_n$ trap for $p \ge 3$, characteristic-2 collapse ($J_n$ reaches $\mathbb{F}_2^n$ in $n$ steps), and the exact multi-input cokernel bypass threshold $m = p - 1$ vs. $m = p - 2$ on $J_2$.

Moreover, the deep dive explicitly separates proved theorems from the **Open Conjecture** on the general minimax horizon $M(n, p) = \max(n(p - 1), p(n - 1) + 1)$ for $(n, p) \ne (2, 3)$. Accordingly, `R15 (93-2)` is **ACCEPTED** as a **Tier 1 Verified Flagship Original**.

---

## 2. Gate 1 — Item-by-Item Completion Audit (`M1`–`M10`)

Every mandatory item from the Stage-1 clearance checklist (`M1`–`M10`) was audited directly against `BinaryKrylovHorizon.lean`, `VerifyV4_93_2.lean`, and `deep_dive_v4_93_2_binary_krylov_horizon.md`:

| ID | Stage-1 Mandatory Requirement | Audited Lean Declaration(s) & Exact Lines | Deep Dive Section | Status |
| :--- | :--- | :--- | :--- | :---: |
| **`M1`** | Native Mathlib `ZMod p` (`[Fact (Nat.Prime p)]`) & `Matrix (Fin n) (Fin n) (ZMod p)`; $\mathrm{GL}_n(\mathbb{F}_p)$ similarity invariance, arbitrary consecutive $n$-step Krylov block spanning, and finite multiplicative order $1 \le P \le p^{n^2}$ | `Vec` (`L63`), `Mat` (`L66`), `krylovVec` (`L73`), `Reachable` (`L82`), `IsFullReach` (`L90`), `IsControllable` (`L94`), `similarity_and_block_basis_invariance` (`L121–L225`) | §1, §3, §4.1 | **Complete** |
| **`M2`** | Odd-prime invertibility dichotomy: singular controllable pairs satisfy $|R_T| \le 2 p^{n-1} < p^n$ for all $p \ge 3, n \ge 1, T$; invertible controllable pairs reach $\mathbb{F}_p^n$ in finite time for all primes $p \ge 2$ | `hyperplane_card_eq` (`L228`), `binary_reachability_invertibility_dichotomy` (`L294–L480`) | §1, §3, §4.2 | **Complete** |
| **`M3`** | Iterated binary Kneser–stabilizer inequality $(1 + N_H(T))|H| \le |R_T|$, spanning-block subgroup bound $p^n \le p^c |H|$, and period-free Krylov upper bound $k n \ge p^n - 1 \implies \mathrm{IsFullReach}(k n)$ | `addStab` (`L485`), `iterBinSum` (`L493`), `iterated_binary_kneser_stabilizer` (`L555`), `spanning_block_subgroup_bound` (`L727`), `nat_pow_sub_one_ratio` (`L786`), `binary_kneser_stabilizer_and_krylov_upper_bound` (`L839–L988`) | §1, §3, §4.3 | **Complete** |
| **`M4`** | Super-Davenport companion `compNilBlock d` of $(t - 1)(t^d - 1)$ for all primes $p \ge 2$ and $d \ge 2$: explicit inverse `compNilBlockInv d`, closed-form orbit, Kalman controllability, and exact minimal period $p d$ | `compNilBlock` (`L993`), `compNilBlockInv` (`L1004`), `nilBlockOrbitVec` (`L1136`), `nilpotent_block_companion_orbit_formula` (`L1155–L1418`) | §1, §3, §4.4 | **Complete** |
| **`M5`** | Odd-prime half-sum parity identity $\sum_{q \in \mathbb{F}_p} q = 0$ and exact unreachability of all $p - 1$ states `missedVec d y = (-y, 0, ..., 0, y)` ($y \ne 0$) at horizon $T = p d$ | `missedVec` (`L1422`), `IsMissedAtPD` (`L1427`), `odd_prime_parity_obstruction_and_exact_missed_set` (`L1443–L1636`) | §1, §3, §4.5 | **Complete** |
| **`M6`** | Cyclic-translate subset-sum surjectivity in $\mathbb{F}_p$, exact iff classification of $R_{pd}$ (missed cardinality $p - 1$), exact super-Davenport horizon $p d + 1$, and linear excess $n - p + 1$ for $n \ge p$ | `subset_translate_surjectivity_and_exact_super_davenport_horizon` (`L1649–L2008`) | §1, §3, §4.6 | **Complete** |
| **`M7`** | Davenport cyclic-shift benchmark (`compCyclic n` has exact horizon $n(p - 1)$ for all $p \ge 2, n \ge 1$) and exact $n = 1$ minimax horizon $M(1, p) = p - 1$ | `compCyclic` (`L2014`), `compCyclicInv` (`L2018`), `davenport_basis_repetition_and_n1_exact_benchmark` (`L2028–L2285`) | §1, §3, §4.7 | **Complete** |
| **`M8`** | Sound-and-complete pure-kernel DP evaluator (`reachVecList`, zero compiler trust) classifying all `6` quadratics over $\mathbb{F}_3^2$ ($M(2, 3) = 5$) and all `18` cubics over $\mathbb{F}_3^3$ ($M(3, 3) = 7$: `12` at $T = 6$, `6` at $T = 7$) plus witnesses at $(5, 5)$, $(6, 5)$, $(7, 7)$ | `encodeVec` (`L2300`), `reachVecList` (`L2409`), `reachVecList_iff` (`L2419`), `isFullReach_iff_reachVecList` (`L2486`), `exceptional_2_3_exhaustive_classification` (`L2533–L2562`), `concrete_super_davenport_witnesses_3_3_to_5_5` (`L2573–L2612`) | §1, §3, §4.8 | **Complete** |
| **`M9`** | Three universal sharp failure boundaries: (1) odd-prime singular shift $J_n$; (2) char-2 collapse ($J_n$ reaches $\mathbb{F}_2^n$ in $n$ steps); (3) multi-input cokernel bypass threshold $m = p - 1$ vs. $m = p - 2$ on $J_2$ | `nilShiftMat` (`L2617`), `ReachableMulti` (`L2621`), `three_sharp_failure_boundaries` (`L2664–L2862`) | §1, §3, §4.9 | **Complete** |
| **`M10`** | Clean isolated build (`0` errors/warnings), 100% `#print axioms` coverage, 0 hygiene defects, explicit Open Conjecture separation, all prior-art cuts (Sundaram–Hadjicostis 2013, Rosenthal–Schumacher–York 1996, Cheng–Qi 2009/2010, Brammer 1972, Saperstone–Yorke 1971, Cauchy 1813, Davenport 1935, Kneser 1953, Olson 1969, DeVos 2014), and live Mathlib4 `CauchyDavenport` overlap check | `VerifyV4_93_2.lean` (`L1–L48`, `29 / 29` declarations audited), `deep_dive_v4_93_2_binary_krylov_horizon.md` (`L1–L169`) | §1, §2, §5, §6 | **Complete** |

**Gate 1 Verdict**: **PASS (`10 / 10` Complete, `0` Partially Complete, `0` Incomplete)**.

---

## 3. Gate 2 — Mathematical, Build, Axiom, Hygiene & Independent Computational Audit

### 3.1 Isolated Clean Build & Exhaustive `#print axioms` Verification
Executed in a fresh isolated `/tmp` directory copying `mathlib_project` excluding `.lake/` and `.git/`, symlinking `.lake/packages` read-only, and running Lean `v4.37.0-rc1`:
- **Isolated Module Build**: `lake build MathlibProject.V4.BinaryKrylovHorizon`
  - **Exit Code**: `0` (`6.0s`, `4,062` jobs)
  - **Errors / Warnings**: **`0` errors, `0` warnings**
- **Standalone Axiom Audit**: `lake env lean VerifyV4_93_2.lean`
  - **Exit Code**: `0` (`3.0s`)
  - **Coverage**: **`29 / 29` theorem and lemma declarations audited** (100% of all `theorem` and `lemma` declarations in `BinaryKrylovHorizon.lean`; missing set verified empty).
  - **Axiom Whitelist Compliance**: Every single declaration (`29 / 29`) depends strictly on `[propext, Classical.choice, Quot.sound]`:
    - `sorryAx`: **`0`**
    - `Lean.ofReduceBool` / `Lean.trustCompiler`: **`0`** (all finite exhaustive checks in `M8` reduce purely inside the Lean 4 kernel via `decide` on the formally verified DP evaluator `reachVecList`)
    - Custom `axiom`: **`0`**

### 3.2 Static Hygiene & Sync Integrity Audit
Audited across `BinaryKrylovHorizon.lean`, `VerifyV4_93_2.lean`, `deep_dive_v4_93_2_binary_krylov_horizon.md`, and `workspace/deep_dives/deep_dive_93_2_binary_krylov_horizon.md`:
- `sorry`: `0`; `admit`: `0`; `native_decide`: `0`; custom `axiom`: `0`; `unsafe`: `0`; `partial def`: `0`; `implemented_by`: `0`; `@[extern`: `0`; `set_option maxHeartbeats`: `0`.
- Dead top-level definitions (`refs = 0`): **`0`** (`62 / 62` declarations live).
- CJK characters: **`0`** across all files.
- Local home-directory path leaks or legacy draft references: **`0`**.
- Workspace deep-dive sync (`WS_DD_SYNC`): **`True`** (byte-identical).
- Deep-dive `#L` line anchors: **`32 / 32` distinct line anchors verified** to exact declaration lines; local Mathlib4 checkout verified to contain `Mathlib/Combinatorics/Additive/CauchyDavenport.lean` as stated in §5.3.

### 3.3 Statement, Quantifier & Independent Python Verification
- **Direct Lean-vs-Prose Check**: Audited all `10` main theorem signatures (`L121`, `L294`, `L839`, `L1155`, `L1443`, `L1649`, `L2028`, `L2533`, `L2573`, `L2664`). Confirmed every quantifier, prime condition (`[Fact (Nat.Prime p)]`, `3 ≤ p`), dimension condition (`2 ≤ d`, `1 ≤ n`), companion sign convention (`-c_i` in last column), and conclusion matches the deep dive verbatim.
- **Independent Python Exact Computation**:
  - **All `6` nonsingular quadratics over $\mathbb{F}_3^2$**: Independently enumerated all `(c0, c1)` with `c0 ∈ {1, 2}`, confirming exact horizons `{(1,0): 4, (1,1): 4, (1,2): 4, (2,0): 4, (2,1): 5, (2,2): 5}` (`4` at $T = 4$, `2` at $T = 5$), and exact unique missed states at $T = 4$: `{(2, 1)}` for $t^2 + t + 2$ and `{(0, 2)}` for $t^2 + 2t + 2$.
  - **All `18` nonsingular cubics over $\mathbb{F}_3^3$**: Independently enumerated all `(c0, c1, c2)` with `c0 ∈ {1, 2}`, confirming exact counts `12` at $T = 6$ and `6` at $T = 7$, with the exact `6` maximizing polynomials `[(1, 0, 2), (1, 2, 0), (1, 2, 2), (2, 0, 1), (2, 2, 0), (2, 2, 1)]` matching §4.8 verbatim.
  - **Higher-prime super-Davenport witnesses**: Confirmed `(5, 5)` ($T^* = 21 > 20$, excess `1`, missed card `4`), `(6, 5)` ($T^* = 26 > 24$, excess `2`, missed card `4`), and `(7, 7)` ($T^* = 43 > 42$, excess `1`, missed card `6`).

**Gate 2 Verdict**: **PASS (100% Clean)**.

---

## 4. Live 3-Dimensional Originality Audit

### 4.1 Search Scope & Verbatim Queries
Live web search queries executed across IEEE Xplore, arXiv, ScienceDirect, Springer, MathSciNet/zbMATH-indexed literature, and Mathlib4 (`2026-12-01`):
1. `"binary" OR "{0,1}" "controllability" "finite field" "Krylov" OR "Davenport" OR "Kneser"`
2. `"linear systems over finite fields" "binary inputs" OR "0-1 inputs" reachability horizon`
3. `"Davenport constant" "controllability" OR "Krylov" OR "companion matrix" sumset`
4. `"Sundaram" "Hadjicostis" 2013 "finite fields" controllability AND "Rosenthal" "Schumacher" "York" 1996`

### 4.2 Closest Matches (Sorted by Relevance)

1. **S. Sundaram & C. N. Hadjicostis (2013)** — *Structural Controllability and Observability of Linear Systems Over Finite Fields with Applications to Multi-Agent Systems*
   - **URL**: `https://doi.org/10.1109/TAC.2012.2204155` (*IEEE Trans. Automat. Control* **58**(1), 60–73, Jan. 2013)
   - **Exact Location**: Sections II–IV (graph-theoretic structural controllability and observability of linear systems over finite fields $\mathbb{F}_q$).
   - **Overlap**: Linear discrete-time systems $x_{k+1} = A x_k + B u_k$ over finite fields and Kalman-rank controllability.
   - **Substantive Difference**: Studies **unconstrained** inputs $u_k \in \mathbb{F}_q$ where controllable systems reach $\mathbb{F}_q^n$ in $n$ steps regardless of whether $A$ is singular. Does **not** impose binary $\{0, 1\}$ actuation over odd primes $p \ge 3$, nor establish the odd-prime singular hyperplane trap (`M2`, `M9`), period-free Kneser–Krylov horizon bound (`M3`), super-Davenport companion obstruction (`M4–M6`), or multi-input cokernel bypass threshold (`M9`).

2. **J. Rosenthal, J. M. Schumacher, & E. V. York (1996)** — *On Behaviors and Convolutional Codes*
   - **URL**: `https://doi.org/10.1109/18.556682` (*IEEE Trans. Inform. Theory* **42**(6), 1881–1891, Nov. 1996)
   - **Exact Location**: Sections II–III (linear systems over finite fields, behaviors, and convolutional code controllability).
   - **Overlap**: Algebraic formulation of finite-field linear dynamical systems and controllability.
   - **Substantive Difference**: Unconstrained finite-field inputs and behavioral trajectories; zero overlap with binary $\{0, 1\}$-actuated Krylov sumset horizons, Kneser stabilizers, or super-Davenport delays over $\mathbb{F}_p^n$ ($p \ge 3$).

3. **J. E. Olson (1969), M. Kneser (1953), & M. DeVos (2014)** — *A combinatorial problem on finite Abelian groups, I* (*J. Number Theory* **1**, 8–10, 1969); *Abschätzung der asymptotischen Dichte von Summenmengen* (*Math. Z.* **58**, 459–484, 1953); *On a generalization of the Cauchy–Davenport theorem* (2014)
   - **URL**: `https://doi.org/10.1016/0022-314X(69)90021-3`
   - **Exact Location**: Exact Davenport constant $D(\mathbb{F}_p^n) = n(p - 1) + 1$ (Olson 1969) and finite abelian sumset stabilizer theorem (Kneser 1953).
   - **Overlap**: Additive-combinatorial baseline ($n(p - 1)$ basis-repetition horizon `M7` and stabilizer framework motivating `M3`).
   - **Substantive Difference**: Classical additive combinatorics studies arbitrary sequences/subsets without dynamical Krylov-orbit structure $v_j = A^j b$. Neither Olson nor Kneser proves the period-free Krylov-block horizon coupling (`M3`) or the explicit companion-matrix super-Davenport phase transition $T^* = p(n - 1) + 1 > n(p - 1)$ (`M4–M6`) or the exceptional $(2, 3)$ / $(3, 3)$ classifications (`M8`).

4. **D. Cheng & H. Qi (2009/2010); R. F. Brammer (1972); S. H. Saperstone & J. A. Yorke (1971)** — Boolean control networks (*IEEE TAC* / *Automatica*, 2009–2010) and positive-input controllability over $\mathbb{R}^n$ (*SIAM J. Control* **10**, 1972; *SIAM J. Control* **9**, 1971)
   - **Overlap**: Restricted-input controllability in adjacent regimes ($p = 2$ Boolean and $\mathbb{R}^n$ nonnegative cones).
   - **Substantive Difference**: `M9` explicitly proves the characteristic-2 collapse (where $\{0, 1\} = \mathbb{F}_2$ eliminates the entire odd-prime obstruction), and $\mathbb{F}_p^n$ has no real convex cone geometry.

5. **Mathlib4 (`leanprover-community/mathlib4`)**
   - **Overlap**: `Mathlib.Combinatorics.Additive.CauchyDavenport` (1D Cauchy–Davenport over `ZMod p`), `ZMod`, `Matrix`, `IsUnit`, `Finset`.
   - **Substantive Difference**: No overlap found within the scope of this search in Mathlib4 for multi-dimensional $\mathbb{F}_p^n$ iterated binary Kneser–stabilizer inequalities, finite-field binary controllability horizons, super-Davenport companion obstructions, or sound-and-complete in-kernel reachability DP.

### 4.3 Three-Dimensional Originality Verdict
- **Dimension A (Statement Originality)**: **High (Uncovered)** — No overlap found within the scope of this search for the odd-prime binary controllability dichotomy (`M2`), period-free Krylov–Kneser horizon bound (`M3`), exact super-Davenport companion horizon $p(n - 1) + 1$ (`M4–M6`), $(2, 3)$/$(3, 3)$ minimax horizon classifications (`M8`), or multi-input cokernel bypass threshold (`M9`).
- **Dimension B (Proof Originality)**: **High** — Clean Dyson-free iterated binary stabilizer induction coupled to a basis-free spanning-block subgroup surjection (`M3`), determinant-free explicit companion inverse and closed-form orbit (`M4`), half-sum parity + cyclic-translate subset-sum surjectivity (`M5–M6`), and pure-kernel sound-and-complete radix-$p$ DP (`M8`).
- **Dimension C (Formalization Originality)**: **High** — First Mathlib4 formalization (`v4.37.0-rc1`) bridging finite-field linear control (`93B05`) and additive combinatorics (`11B13`) with `29 / 29` kernel-verified declarations and zero `native_decide` or `sorry`.
- **Honest Tier Assignment**: **Tier 1 Verified Flagship Original**.

---

## 5. Post-Acceptance Evaluation (Dimensions 3, 4, 5)

- **Dimension 3 (Mathematical Depth & Generality)**: **9.6 / 10** — All main structural theorems hold uniformly over all primes `[Fact (Nat.Prime p)]` (or all odd primes $p \ge 3$) and arbitrary dimensions $n$, revealing a genuinely non-obvious super-Davenport linear delay $n - p + 1$ and an exceptional small-case anomaly $M(2, 3) = 5 > 4$, with an explicit, disciplined separation of the remaining general-$M(n, p)$ open conjecture.
- **Dimension 4 (Formalization Engineering & Verification Hygiene)**: **9.8 / 10** — `2,862` lines, `62 / 62` live declarations, `29 / 29` theorems/lemmas strictly within standard axioms, blazing-fast `6.0s` isolated build (`4,062` jobs, `0` errors/warnings), pure-kernel sound-and-complete DP eliminating `native_decide` entirely, `0` hygiene defects, and byte-identical workspace deep-dive sync.
- **Dimension 5 (Exposition, Prior-Art Honesty & Accessibility)**: **9.6 / 10** — Crisp 100% English deep dive with beginner-friendly glossary, exact `32 / 32` verified `#L` anchors, thorough prior-art cuts across both `93B05` and `11B13` plus a verified local Mathlib4 overlap audit, and transparent framing of the Open Conjecture boundary.
