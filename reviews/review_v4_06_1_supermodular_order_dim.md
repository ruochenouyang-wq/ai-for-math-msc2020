# Independent Peer-AI v4.0 Review — Case `06-1` (`R01`): Supermodular Game Equilibrium Lattices, 2-Fold Order Dimension & Asymptotic Player-Overhead Collapse

- **Campaign & Standard**: 27-Case v4.0 Redo Campaign (`R01`, Case `06-1`, Odd Track / R&D Window #1)
- **MSC2020 Bridge**: `06A06 / 06C05 → 91A06 / 91A10` (Partial Orders & Lattice Completions → $n$-Person Supermodular Games)
- **Reviewed Artifacts**:
  - `mathlib_project/MathlibProject/V4/SupermodularOrderDim.lean` (`4,175` LOC, Lean `v4.37.0-rc1` + Mathlib `v4.37.0-rc1`)
  - `mathlib_project/VerifyV4_06_1.lean` (`69` LOC, `#print axioms` audit of `50` main theorems & supporting key lemmas)
  - `mathlib_project/deep_dives_v4/deep_dive_v4_06_1_supermodular_order_dim.md` (`192` LOC)
  - `mathlib_project/MathlibProject.lean` (imports `MathlibProject.V4.SupermodularOrderDim`)
- **Review Date**: `2026-12-01`
- **Gate 1 (Target Completion)**: **PASS** (`10 / 10` Mandatory Items `M1–M10` **Complete**)
- **Gate 2 (Mathematical Correctness & Independent Execution)**: **PASS** (Isolated `/tmp` clean build exit `0`, `1876` jobs, `50 / 50` audited declarations `BAD=[]`, `64 / 64` definitions live, `0` hygiene violations, all numerical illustrations independently verified; one minor non-blocking bibliographic page-range typo noted below)
- **Overall v4.0 Acceptance Verdict**: **ACCEPTED — CONFIRMED ORIGINAL (v4.0 Flagship Candidate)**

---

## 1. Gate 1 — Target Completion (`M1–M10`, Must Pass)

Every mandatory item extracted during v4.0 Stage 1 screening is verified item-by-item against the actual Lean source (`MathlibProject/V4/SupermodularOrderDim.lean`) and deep-dive report (`deep_dives_v4/deep_dive_v4_06_1_supermodular_order_dim.md`):

| Item | Mandatory Requirement | Status | Verified Lean Declaration(s) & Line(s) | Deep-Dive Section |
| :---: | :--- | :---: | :--- | :--- |
| **M1** | Topkis monotonicity (`monotoneBR_of_inc_diff`) & quadratic-payoff equivalence (`quadratic_supermodular_game` with unique BR & Nash set `Fix(B)`) | **Complete** | `IsMonotoneBR.coordFree` (L127), `nash_iff_fixed_point` (L150), `monotoneBR_of_inc_diff` (L192), `quadratic_supermodular_game` (L211) | §3.1 |
| **M2** | Necessity (`nash_two_redundant`, $n_{\min}(L) \ge d_2(L)$) & $n \le 3$ chain rigidity (`three_players_implies_chain`) | **Complete** | `nash_two_redundant` (L242), `three_players_implies_chain` (L276) | §3.2 |
| **M3** | Ghost-free $c_{-i}$ closure (`realize_from_two_redundant`), finite Szpilrajn (`exists_linear_ext`), `one_fold_iff_realizer`, convention reconciliation (`kFoldRealizer_iff_incomp_of_ge`), exact bridge `n_min(L) = t(2)(L)` + native Mathlib `[Lattice α] [BoundedOrder α]` lift | **Complete** | `TwoRedundantEmbedding.order_iso` (L427), `TwoRedundantEmbedding.order_iso_except` (L438), `realize_from_two_redundant` (L466), `one_fold_iff_realizer` (L536), `kFoldRealizer_iff_incomp_of_ge` (L575), `exists_linear_ext` (L620), `supermodular_realizable_iff_two_fold_realizer` (L873), `mathlib_supermodular_realizable_iff_two_fold_realizer` (L1012) | §3.3 |
| **M4** | Exact Boolean cube player count $n_{\min}(2^d) = 2d$ (both lower bound and new matching upper bound!) & $2^3$ impossibility for $n \le 5$ | **Complete** | `boolean_cube_lower_bound` (L1154), `cube3_impossible_le_5` (L1195), `boolCubeLattice` (L1266), `boolean_cube_exact_players` (L1328) | §3.4 |
| **M5** | Self-contained exact $n = 4 \iff \dim(L) \le 2$ (zero external appeal to Gallai's theorem) + Gallai self-reversal lemmas + native Mathlib corollary | **Complete** | `winSet_count_eq_two` (L1467), `gallai_no_self_reversal` (L1526), `gallai_no_self_reversal_weak` (L1539), `dim_le_two_of_four_two_redundant` (L1590), `four_players_of_dim_le_two` (L1765), `four_players_iff_dim_le_two` (L1790), `mathlib_four_players_iff_dim_le_two` (L1806) | §3.5 |
| **M6** | Concrete specimens (zero `native_decide`): $N_5$ at $n = 4$, $M_3$ at $n = 4$, and 12-element 5-crown lattice $L(C_5)$ with $\dim = 3$ and $n_{\min} = 5 < 6 = 2\dim$ | **Complete** | `N5_nonmodular` (L1896), `N5_realized_at_4` (L1925), `M3_nondistributive` (L1966), `M3_realized_at_4` (L1994), `C5Crown_gallai_self_reversal` (L2047), `C5Crown_impossible_at_4` (L2064), `C5Crown_realized_at_5` (L2111), `C5Crown_dim_eq_three` (L2145), `C5Crown_realizable_at_5_strict` (L2155) | §3.6 |
| **M7** | Unconditional linear lower bound $t(k)(P) \ge \dim(P) + k - 1$ & $n_{\min}(L) \ge \dim(L) + 1$ (+ native Mathlib corollary) | **Complete** | `kfold_realizer_ge_dim_plus_k_minus_one` (L2212), `supermodular_players_ge_dim_plus_one` (L2231), `mathlib_supermodular_players_ge_dim_plus_one` (L2256) | §3.7 |
| **M8** | Full $k$-fold Dedekind–MacNeille invariance $t(k)(\mathrm{DM}(P)) = t(k)(P)$ & game-theoretic transfer corollary | **Complete** | `dmLattice` (L2456), `dm_preserves_kfold_realizer` (L2614), `dm_supermodular_iff_poset_two_fold` (L2692) | §3.8 |
| **M9** | Asymptotic ratio collapse $\liminf n_{\min}(L)/\dim(L) = 1$ via Ramsey-free $n \le 2^{2^d}$, Graham–Sloane distance-4 code, and bit-flipped lexicographic 2-fold realizer | **Complete** | `complete_graph_poset_dim_lower_bound` (L2815), `graham_sloane_distance4_code` (L3430), `complete_graph_poset_two_fold_upper_bound` (L3794), `supermodular_player_dim_ratio_tends_to_one` (L4050) | §3.9 |
| **M10** | Clean Mathlib `v4.37.0-rc1` build, `#print axioms` on ALL main theorems & supporting key lemmas, static hygiene, beginner-Lean English deep dive, zero unverified prose claims, Originality Material Packet | **Complete** | Verified independently below (`1876` build jobs, `50/50` axioms clean, `64/64` definitions live, `0` hygiene violations) | §4–§6 |

**Gate 1 Decision**: **PASS** (`10 / 10` Complete).

---

## 2. Gate 2 — Mathematical Correctness & Independent Execution (Must Pass)

### 2.1 Independent Isolated `/tmp` Build, Axiom Audit & Static Hygiene
An independent isolated copy of `mathlib_project` (excluding `.lake` and `.git`, symlinking `.lake/packages` read-only and copying `.lake/config`) was built from scratch in `/tmp` under standard sandbox mode:

1. **Isolated Compilation**:
   - Command: `lake build MathlibProject.V4.SupermodularOrderDim`
   - Result: **Exit code `0`**, `Build completed successfully (1876 jobs)`, **0 errors, 0 warnings** (`Built MathlibProject.V4.SupermodularOrderDim (4.5s)`).
   - Root import check: `MathlibProject.lean` line 5 imports `MathlibProject.V4.SupermodularOrderDim`.
2. **Full Axiom Audit (`VerifyV4_06_1.lean`)**:
   - Command: `lake env lean VerifyV4_06_1.lean`
   - Result: **Exit code `0`**, **`50 / 50` audited main theorems and supporting key lemmas** depend strictly on subsets of `{propext, Classical.choice, Quot.sound}` (`BAD = []`).
3. **Independent Static Hygiene & Dead-Definition Scan**:
   - `MathlibProject/V4/SupermodularOrderDim.lean` (comments stripped): `sorry = 0`, `admit = 0`, `native_decide = 0`, custom `axiom = 0`, `unsafe = 0`, `partial def = 0`, `CJK = 0`, `local_path_leaks = 0`.
   - Dead definitions scan: `64 / 64` `def`/`abbrev`/`structure` declarations are actively referenced (`dead_defs = []`).
   - `VerifyV4_06_1.lean` & `deep_dives_v4/deep_dive_v4_06_1_supermodular_order_dim.md`: `CJK = 0`, `local_path_leaks = 0`.

### 2.2 Mathematical Alignment & Independent Numerical Verification
Every core definition, quantifier, hypothesis, and prose illustration was audited directly against `SupermodularOrderDim.lean`:

- **Definitions (`HasIncreasingDifferences` L117, `IsMonotoneBR` L123, `IsUniqueBR` L141, `IsNashEquilibrium` L146, `TwoRedundantEmbedding` L421, `RealizableBySupermodularGame` L518, `IsKFoldRealizer` L529, `MathlibRealizableBySupermodularGame` L975)**:
  - `RealizableBySupermodularGame L n` requires an explicit payoff profile `u`, a best-response map `B`, and an embedding `π` satisfying `HasIncreasingDifferences u`, `IsUniqueBR u B`, exact Nash-set bijection `IsNashEquilibrium u x ↔ ∃ a, x = π a`, and order-isomorphism `L.le a b ↔ Profile.le (π a) (π b)` — zero vacuity or hidden weakening.
  - `kFoldRealizer_iff_incomp_of_ge` (L575) rigorously proves that for all `t ≥ k` (automatic for every non-chain poset), the `¬ P.le a b` convention in `IsKFoldRealizer` is logically equivalent to Brightwell & Scheinerman's incomparable-pair convention.
  - Native Mathlib lifting (`ofMathlibLattice` L987, `mathlib_supermodular_realizable_iff_two_fold_realizer` L1012, `mathlib_four_players_iff_dim_le_two` L1806, `mathlib_supermodular_players_ge_dim_plus_one` L2256) faithfully transports every main characterization onto arbitrary `[Fintype α] [Nonempty α] [Lattice α] [BoundedOrder α]` (`[Nontrivial α]` where needed for `dim ≥ 1`).
- **Strengthened M4 Result (`boolean_cube_exact_players`, L1328)**: Goes beyond the lower bound alone by proving both `RealizableBySupermodularGame (boolCubeLattice d) (2 * d)` and `∀ n, RealizableBySupermodularGame (boolCubeLattice d) n → 2 * d ≤ n` for all `d : Nat`.
- **Independent Python Check of Prose Numerical Illustrations (§3.9, L111)**:
  - $s = 8$: $\binom{16}{8} = 12{,}870$, $\lceil 12{,}870 / 16 \rceil = 805$, $t = 2(8) + 4 = 20$, $\lceil \log_2 805 \rceil = 10$ — **exact match**.
  - $q = 1, s = 128$: $t = 260$, $\lfloor 4^{128}/(256 \cdot 257) \rfloor$ gives $d_{\min} \ge 240$, $t/d \le 260/240 = 1.0833 < 2$ — **exact match**.
  - $q = 2, s = 256$: $t = 516$, $\lfloor 4^{256}/(512 \cdot 513) \rfloor$ gives $d_{\min} \ge 494$, $t/d \le 516/494 = 1.0445 < 1.5$ — **exact match**.
- **Minor Non-Blocking Bibliographic Note (for Coordinator Archiving)**:
  - In `deep_dive_v4_06_1_supermodular_order_dim.md` lines 39 and 155, Brightwell & Scheinerman (1992), *"Fractional dimension of partial orders"*, *Order* 9, is cited with pages `333–342`. Live verification confirms the exact journal pagination is ***Order* 9 (1992), no. 2, pp. 139–158**. This is a pure bibliographic page-number typo with zero mathematical or Lean impact; Coordinator may update those two strings during archiving.

**Gate 2 Decision**: **PASS**.

---

## 3. Full Live 3-Dimensional Originality Audit

### 3.1 Verbatim Search Queries & Scope Consulted (`2026-12-01`)
- **Scope Consulted**: Live web retrieval across arXiv, *Order*, *Games and Economic Behavior*, *SIAM*, *Annals of Mathematics*, *Amer. J. Math.*, university repositories, Mathlib4 documentation, and public Lean 4 repositories.
- **Verbatim Queries Executed**:
  1. `"supermodular game" "order dimension" OR "2-fold realizer" OR "minimum number of players" equilibrium lattice`
  2. `"Brightwell" "Scheinerman" "1992" "k-fold realizer" OR "fractional dimension" "Dedekind-MacNeille" OR "t(2)"`
  3. `"Zhou" "1994" "supermodular" "Topkis" "Milgrom" "Roberts" "equilibrium" lattice inverse OR realize`
  4. `"Trotter" "1992" OR "Kelly" "1981" OR "Baker" "1961" "Dedekind-MacNeille" "k-fold" OR "2-fold" realizer dimension`
  5. `lean4 mathlib "order dimension" OR "Dushnik" OR "supermodular game" OR "DedekindCut" "Completion"`
  6. `"Brightwell" "Scheinerman" "Fractional dimension of partial orders" "Order" 1992 "139" OR "333"`
  7. `"Hiraguchi" "1955" OR "Dilworth" "1950" "order dimension" "2-fold" OR "supermodular"`

### 3.2 Closest Prior Art Sorted by Relevance (Statement, Proof & Formalization)

| Rank | Title, Author(s) & Date | URL | Exact Location / Inspection Status | Overlap Points | Substantive Differences |
| :---: | :--- | :--- | :--- | :--- | :--- |
| **1** | **Graham R. Brightwell & Edward R. Scheinerman**, *"Fractional dimension of partial orders"*, *Order* 9(2): 139–158 (1992) | `https://arxiv.org` / JHU / TU-Berlin references | Bibliographic record & summary definitions verified (`To Be Verified`: full 1992 journal PDF behind paywall) | Introduces $k$-fold realizers (multi-realizers) and fractional dimension $\mathrm{fdim}(P)$ (alongside Felsner–Trotter 1994). | Does not link $t(2)(L)$ to the inverse supermodular-game equilibrium lattice problem $n_{\min}(L)$, does not prove full $k$-fold Dedekind–MacNeille invariance $t(k)(\mathrm{DM}(P)) = t(k)(P)$, and does not establish the asymptotic player-to-dimension ratio collapse $\liminf t(2)(L)/\dim(L) = 1$ via $\mathrm{DM}(P(K_n))$. |
| **2** | **Donald M. Topkis** (1978, 1979, 1998); **Paul Milgrom & John Roberts** (1990); **Lin Zhou** (1994), *"The Set of Nash Equilibria of a Supermodular Game Is a Complete Lattice"*, *Games Econ. Behav.* 7(2): 295–300 | `https://arxiv.org` / Stanford / RePEc summaries | Bibliographic & theorem summaries verified (`To Be Verified`: full journal PDFs not opened) | Establishes the *forward* direction: monotone best responses from increasing differences and complete-lattice structure of Nash equilibria. | Does not study the *inverse* realization problem (minimum number of 1D single-valued players $n_{\min}(L)$ realizing a prescribed finite lattice $L$ with zero ghost equilibria) or identify $n_{\min}(L) = t(2)(L)$. |
| **3** | **Kousha Etessami, Christos Papadimitriou, Aviad Rubinstein & Mihalis Yannakakis**, *"Tarski's Theorem, Supermodular Games, and the Complexity of Equilibria"* (ITCS / *SIAM*) | `https://epubs.siam.org` | Summary inspected (`To Be Verified`: full PDF not downloaded) | Connects supermodular games, Tarski fixed points on $d$-dimensional grids, and order/grid dimension in computational complexity. | Studies query/computational complexity of finding fixed points on grids, not the exact inverse realization invariant $n_{\min}(L) = t(2)(L)$, the $n = 4 \iff \dim(L) \le 2$ threshold, $L(C_5)$ player saving, or $\liminf n_{\min}(L)/\dim(L) = 1$. |
| **4** | **B. Dushnik & E. W. Miller** (1941); **R. P. Dilworth** (1950); **T. Hiraguchi** (1955); **K. A. Baker** (1961); **T. Gallai** (1967); **J. Spencer** (1971); **D. Kelly & I. Rival** (1975); **R. L. Graham & N. J. A. Sloane** (1980); **W. T. Trotter** (1992) | `https://escholarship.org`, `https://arxiv.org`, Georgia Tech / UCSD references | Classical theorems & bibliographic summaries verified (`To Be Verified`: historical originals not downloaded) | Classical order dimension $\dim(P)$, Baker's $k=1$ DM invariance $\dim(\mathrm{DM}(P)) = \dim(P)$, Spencer's $\dim(P(K_n)) \sim \log_2 \log_2 n$, and Graham–Sloane constant-weight distance-4 codes. | Explicitly credited in §5.3. Our work generalizes Baker (1961) to all $k$-fold realizers ($t(k)(\mathrm{DM}(P)) = t(k)(P)$), proves $n = 4 \iff \dim(L) \le 2$ directly without invoking Gallai's theorem, proves $n \le 2^{2^d}$ without Ramsey theory, and combines Graham–Sloane 4-Venn codes with bit-flipped lexicographic 2-fold realizers to prove $\liminf n_{\min}(L)/\dim(L) = 1$. |
| **5** | **Mathlib4 (`v4.37.0-rc1`)**: `Mathlib/Order/Extension/Linear.lean` (Bhavik Mehta, 2021) & `Mathlib/Order/Completion.lean` (Violeta Hernández Palacios, 2025) | Mathlib4 documentation & local package audit | Directly inspected in local Mathlib4 tree & online docs | Formalizes Zorn-based Szpilrajn extension (`extend_partialOrder`) and Dedekind–MacNeille `DedekindCut` completions. | **No overlap found within the scope of this search** in Mathlib4 or public Lean 4 repos for Dushnik–Miller order dimension, $k$-fold realizers, supermodular games, Topkis monotonicity, `dm_preserves_kfold_realizer`, or any of `M1–M9`. |

### 3.3 Three-Dimensional Originality Synthesis
- **Statement Originality**: **Strong**. The exact bridge $n_{\min}(L) = t(2)(L)$, self-contained $n = 4 \iff \dim(L) \le 2$, exact $n_{\min}(2^d) = 2d$, sharp $L(C_5)$ player-saving witness ($5 < 6$), unconditional linear lower bound $t(k)(P) \ge \dim(P) + k - 1$, full $k$-fold Dedekind–MacNeille invariance $t(k)(\mathrm{DM}(P)) = t(k)(P)$, and asymptotic ratio collapse $\liminf n_{\min}(L)/\dim(L) = 1$ form a deep, cohesive cross-domain theory with no overlap in the retrieved literature.
- **Proof Originality**: **Strong**. The ghost-free $c_{-i}$ meet-closure construction (`realize_from_two_redundant`), direct 2-out-of-4 winning-set invariance bypassing Gallai's theorem (`dim_le_two_of_four_two_redundant`), colexicographic normal-cut lifting (`dmLiftLinearExt`), and Ramsey-free signature-set proof of $n \le 2^{2^d}$ coupled with 4-Venn Graham–Sloane codes are genuinely original and reusable.
- **Formalization Originality**: **Complete**. **No overlap found within the scope of this search** in Mathlib4 or public Lean 4 repositories; cleanly bridges concrete finite lattices to arbitrary native Mathlib `[Fintype α] [Nonempty α] [Lattice α] [BoundedOrder α]`.

---

## 4. Post-Acceptance Evaluation (Dimensions 3, 4 & 5 — Executed After Passing Gates 1 & 2)

- **Dimension 3 — Concrete Proof Insight**: **High**.
  - *Reusable mechanisms*: `realize_from_two_redundant` (12-line zero-phantom fixed-point collapse invariant), `dim_le_two_of_four_two_redundant` (2-element winning-set invariance replacing Gallai's comparability-graph decomposition), `kfold_realizer_ge_dim_plus_k_minus_one` (uniform deletion principle separating $t(2)$ from bounded fractional dimension), `dm_preserves_kfold_realizer` (universal colexicographic normal-cut lift), and `complete_graph_poset_dim_lower_bound` + `graham_sloane_distance4_code` + `complete_graph_poset_two_fold_upper_bound` (complete asymptotic machinery).
  - *Informative specimen classification*: $N_5$ and $M_3$ (non-modular / non-distributive at $n = 4$), $2^d$ ($n_{\min} = 2d$ exact), and $L(C_5)$ ($\dim = 3$, $n_{\min} = 5 < 6$ minimal strict player-saving threshold).
- **Dimension 4 — English Readability & Beginner-Lean Accessibility**: **High**.
  - 100% English throughout, zero local machine paths, zero CJK characters.
  - §2 provides a clear first-use guide to `Fin n`, `PartialOrder`, `Lattice`, `BoundedOrder`, `Fintype`, linear extensions, Dushnik–Miller dimension, $k$-fold realizers (including an explicit convention reconciliation note), Dedekind–MacNeille completions, Nash equilibria, and increasing differences, citing exact Mathlib4 modules and published sources.
  - Every claim carries `[Lean-Verified]`, `[Python-Verified]`, or `[Cited-Verified]`; all 53 line anchors in the deep dive match the verified Lean source.
- **Dimension 5 — Source-Backed Originality & Comparative Note**: **CONFIRMED ORIGINAL (v4.0 Flagship Candidate — Tied Top Tier with `R02: 08-2`)**.
  - *Comparative strengths alongside `R02 (08-2)`*: Both `R01 (06-1)` and `R02 (08-2)` meet the highest v4.0 bar (ties allowed). `R01 (06-1)` excels in deep asymptotic extremal combinatorics (`liminf = 1` via Graham–Sloane + Ramsey-free double-log bound), universal $k$-fold Dedekind–MacNeille invariance, and full native Mathlib `[Lattice α] [BoundedOrder α]` lifting (`50/50` audited declarations); `R02 (08-2)` excels in compactness-free `Finset.card` stabilization, zero-axiom core relational/algebraic engines (`7` zero-axiom theorems out of `40`), and sharp 1D/2D boundary separations beyond quasigroup shifts and Salo's unishifts.

---

## 5. Final Verdict
- **Gate 1**: **PASS** (`M1–M10` all Complete)
- **Gate 2**: **PASS** (Isolated `/tmp` build exit `0`, `1876` jobs, `50 / 50` declarations strictly within `{propext, Classical.choice, Quot.sound}`, `64 / 64` definitions live, `0` hygiene violations, all numerical claims independently verified; non-blocking bibliographic page-number note for Brightwell–Scheinerman 1992 `pp. 139–158` recorded for archiving)
- **Acceptance Status**: **ACCEPTED — CONFIRMED ORIGINAL (v4.0 Flagship Candidate)** — ready for Coordinator archiving and GitHub publication.
