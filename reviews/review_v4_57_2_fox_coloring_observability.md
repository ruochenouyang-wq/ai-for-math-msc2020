# Independent Stage-3 Review (v4.0): Case `P4-01 (57-2)` — Symmetric 2-of-3 Local Observability for Odd-Prime Fox Knot Colorings

- **Case ID**: `P4-01 (57-2)` — `FoxColoringObservability.lean`
- **Track & R&D Window**: Odd Track — R&D Window #1 (`mathlib_project/`)
- **MSC2020 Cross-Domain Route**: `57K10` (Knot theory: Fox $p$-colorings, dihedral quandles, Reidemeister moves, bridge number, connected sums) $\longrightarrow$ `93B07` (Linear-system observability over $\mathbb{F}_p$, local sensor-arc propagation & hypergraph zero forcing)
- **Reviewed Artifacts**:
  - `mathlib_project/MathlibProject/V4/FoxColoringObservability.lean` (`2,284` lines, `112` top-level declarations: `42` defs/structs/abbrevs/instances + `70` theorems/lemmas)
  - `mathlib_project/VerifyV4_57_2.lean` (`54` lines, `28/28` main theorems & key bridges audited via `#print axioms`)
  - `mathlib_project/deep_dives_v4/deep_dive_v4_57_2_fox_coloring_observability.md` (`228` lines, 100% English, byte-identical to `workspace/deep_dives/deep_dive_57_2_fox_coloring_observability.md`)
- **Stage-3 Verdict**: **PASS — Tier 1 Verified Flagship Original** *(accepted on first pass — zero blockers!)*

---

## 1. Executive Decision Summary

Case `P4-01 (57-2)` passes every v4.0 Stage-3 acceptance gate on first submission with zero blockers and earns **Tier 1 Verified Flagship Original**:

1. **Genuine Cross-Domain Discovery (`57K10 × 93B07`)**: While Blair–Kjuchukova–Velazquez–Villanueva (2020) introduced the *directed* Wirtinger propagation number $\omega(D)$ (satisfying $\min_D \omega(D) = \mathrm{br}(K)$), Kauffman & Lopes (2008) studied the orthogonal minimum *color-count* invariant $\mathrm{mincol}_p(K)$, AIM Minimum Rank (2008) studied standard graph zero forcing, and Piehowski (2026) studied monochromatic-or-rainbow hypergraph lean colorings, this work is the first to define and analyze the odd-characteristic **symmetric 2-of-3 Fox propagation closure** $\mathrm{cl}_{\mathrm{sym}}$ (`symObsNum`, unlocking reverse forcing $(u_1, u_2) \mapsto \text{over}$ via $2^{-1} \in \mathbb{F}_p^\times$), establish the universal odd-prime three-tier observability sandwich $\nu_p(D) \le Z_{\mathrm{Fox}}^{\mathrm{sym}}(D) \le \omega_{\mathrm{Wirt}}(D)$, separate all three tiers simultaneously ($1 < 2 < 3$) and invert the sandwich at characteristic $2$ ($\nu_2 = 3 > 2 = Z_{\mathrm{Fox}}^{\mathrm{sym}}$) on the Borromean link, break strictly below bridge number on prime 3-bridge knots ($8_5$, $8_{20}$: $2 < 3$), and prove an **unconditional** infinite linear separation $\omega_{\mathrm{Wirt}}(8_5^{\# m}) - Z_{\mathrm{Fox}}^{\mathrm{sym}}(8_5^{\# m}) = m \to \infty$ for all $m \ge 1$.
2. **Exemplary Native Mathlib4 Execution (`M1`–`M10`)**: Bridges Fox colorings directly to Mathlib4's `Quandle.Dihedral p`, `Quandle.fix`, `Quandle.dihedralAct.inv`, and `Shelf.self_distrib`, proving explicit `LinearEquiv`s and `Module.finrank` invariance under all three Reidemeister moves (I, II, III) for every prime $p$, alongside verified pure-kernel GMP bitmask certificates (`0` `native_decide`) and unconditional connected-sum lower bounds and exact additivity for all three invariants.

---

## 2. Gate 1 — Item-by-Item Pre-Coding Checklist Audit (`M1`–`M10`)

All `10 / 10` pre-coding checklist items are **Complete**, with exact verified Lean 4 declarations and line anchors in `MathlibProject/V4/FoxColoringObservability.lean`:

| Item | Requirement | Lean 4 Declarations & Verified Anchors | Deep Dive Section | Status |
| :---: | :--- | :--- | :---: | :---: |
| **M1** | Native `ZMod p` `Submodule`, `Module.finrank`, and exact bridge to Mathlib `Quandle.Dihedral p` | `foxColoringSpace` (`#L67`), `foxNullity` (`#L87`), `IsDihedralQuandleColoring` (`#L101`), `dihedralQuandle_isInvolutory` (`#L106`), `foxColoring_iff_dihedralQuandleColoring` (`#L119`), `one_le_foxNullity` (`#L132`) | §3, §4.1 | **Complete** |
| **M2** | Formal `LinearEquiv`s & `foxNullity` invariance under Reidemeister I, II, and III for every prime `p` | `IsReidemeister1`/`2`/`3` (`#L162`, `#L234`, `#L350`), `reidemeister1`/`2`/`3_linearEquiv` (`#L171`, `#L248`, `#L366`), `reidemeister_invariance_foxNullity` (`#L481`) | §3, §4.2 | **Complete** |
| **M3** | Directed Wirtinger vs. symmetric 2-of-3 closure, odd-prime soundness, restriction injectivity, and universal three-tier sandwich | `wirtStep`/`symStep` (`#L498`, `#L505`), `wirtClosure`/`symClosure` (`#L512`, `#L516`), `symObsNum`/`wirtNum` (`#L969`, `#L974`), `sym_step_sound_odd` (`#L1049`), `sym_forcing_restriction_injective` (`#L1074`), `odd_prime_three_tier_observability_sandwich` (`#L1096`) | §3, §4.3 | **Complete** |
| **M4** | General reduced-diagram lower bound $2 \le Z_{\mathrm{Fox}}^{\mathrm{sym}}(D)$ for $n \ge 2$ | `IsReducedDiagram` (`#L1111`), `reduced_diagram_sym_ge_two` (`#L1117`) | §3, §4.3 | **Complete** |
| **M5** | Simultaneous strict three-tier separation `1 < 2 < 3` on Borromean link across all odd primes $p$ | `borromeanDiagram` (`#L1143`), `wirtNum_ge_three_of_mask` (`#L1174`), `borromean_strict_three_tier_separation` (`#L1195`) | §3, §4.5 | **Complete** |
| **M6** | Sharp characteristic-2 inversion $\nu_2 = 3 > 2 = Z_{\mathrm{Fox}}^{\mathrm{sym}}$ on Borromean link | `borromean_char2_inversion` (`#L1263`) | §3, §4.5 | **Complete** |
| **M7** | Strict break below bridge number on prime 3-bridge knot $8_5$ (reverse-forcing trajectory, $\nu_3 = \nu_7 = 2$, $2 < 3$) + bonus witness $8_{20}$ | `knot85Diagram` (`#L1320`), `knot820Diagram` (`#L1326`), `knot85F3NonConst` (`#L1332`), `knot85F7NonConst` (`#L1341`), `knot85_sym_seed_01` (`#L1380`), `knot85_wirt_seed_012` (`#L1391`), `knot_8_5_strict_below_bridge` (`#L1409`) | §3, §4.6 | **Complete** |
| **M8** | General connected-sum unconditional lower bounds, optimal-seed exact additivity for both `symObsNum` and `wirtNum`, and exact `foxNullity` additivity | `connectSum` (`#L1523`), `connectSum_sym_closed_union` (`#L1771`), `connectSum_wirt_closed_union` (`#L1817`), `connectSum_foxNullity` (`#L1860`), `connected_sum_observability_bounds` (`#L1958`) | §3, §4.7 | **Complete** |
| **M9** | Infinite connected-sum family $8_5^{\# m}$ (`iterated85 k`) with unconditional exact `foxNullity 3 = m+1`, `symObsNum = m+1`, `wirtNum = 2m+1`, and linear gap `wirtNum - symObsNum = m` | `iterated85` (`#L2201`), `iterated_8_5_exact_linear_gap` (`#L2215`) | §3, §4.7 | **Complete** |
| **M10** | Clean build, `28/28` axiom audit, static hygiene, live-verified bibliography, Standing Rule #4 mirror sync | `VerifyV4_57_2.lean` (`#L1–#L54`), `deep_dive_v4_57_2_fox_coloring_observability.md` | §3, §5, §6 | **Complete** |

---

## 3. Gate 2 — Mathematical, Computational, Build & Bibliographic Audit

### 3.1 Isolated Clean Build & Axiom Audit
An isolated clean build directory was constructed under `/tmp` (linking only `.lake/packages`), compiling `MathlibProject.V4.FoxColoringObservability` from scratch and executing `lake env lean VerifyV4_57_2.lean`:

- **Isolated Clean Build**: **`BUILD_EXIT=0`** in **`5.41s`** (`4,064` jobs, **`0` errors**, **`0` warnings**, **`0` `maxHeartbeats`**).
- **Standalone Axiom Audit (`VerifyV4_57_2.lean`)**: **`VERIFY_EXIT=0`** in **`3.18s`** — **`28 / 28`** audited declarations (all 9 main theorems plus 19 core bridges and lemmas) depend strictly on **`[propext, Classical.choice, Quot.sound]`** (`0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` custom axioms).

### 3.2 Static Hygiene & Standing Rule #4 Mirror Audit
- **`FoxColoringObservability.lean`** (`2,284` lines, `125,794` bytes): `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom `axiom`, `0` `unsafe`, `0` `partial `, `0` `implemented_by`, `0` `@[extern`, `0` `maxHeartbeats`, `0` `maxRecDepth`, `0` dead defs across all `42` definitions/structures/abbreviations/instances, `0` CJK characters, `0` local home-directory path leaks.
- **`VerifyV4_57_2.lean`** (`54` lines): `0` code-level forbidden tokens, `0` CJK, `0` local home-directory path leaks.
- **Deep Dive & Mirror**: `deep_dive_v4_57_2_fox_coloring_observability.md` (`228` lines, `42,414` bytes) is byte-identical (`True`) to `workspace/deep_dives/deep_dive_57_2_fox_coloring_observability.md`, with `0` CJK and `0` local home-directory path leaks.

### 3.3 Definitions, Quantifiers & Independent Python Verification
Direct inspection of `reidemeister3_linearEquiv` (`#L366`, directly invoking `Shelf.self_distrib` on `Quandle.Dihedral p`), `reidemeister_invariance_foxNullity` (`#L481`), `borromean_strict_three_tier_separation` (`#L1195`), `borromean_char2_inversion` (`#L1263`), `knot_8_5_strict_below_bridge` (`#L1409`), `connected_sum_observability_bounds` (`#L1958`), and `iterated_8_5_exact_linear_gap` (`#L2215`) confirms non-vacuous universal quantification and clean separation between Lean-proved results and cited 3D isotopy/Schubert identifications (§5.1).

Independent Python verification reproduced all concrete invariants via exact Gaussian elimination mod $p$ and exhaustive seed search:
- **Borromean diagram** (`6` arcs, `6` crossings): `symObsNum = 2` (`(0, 1)`), `wirtNum = 3` (`(0, 1, 2)`), `ν_3 = ν_5 = 1`, and `ν_2 = 3 > 2`.
- **Prime 3-bridge knot $8_5$** (`8` arcs, `8` crossings): `symObsNum = 2` (`(0, 1)`), `wirtNum = 3` (`(0, 1, 2)`), `ν_3 = 2`, `ν_7 = 2`, `ν_5 = 1`.

### 3.4 Live Bibliographic Verification (`7 / 7` Citations Verified Verbatim)
Every citation in `## References` was live-verified via web search:
1. **R. H. Fox (1962)**, *A Quick Trip Through Knot Theory*, in *Topology of 3-Manifolds and Related Topics* (M. K. Fort, Jr., ed.), Prentice-Hall, pp. 120–167 — **Verified**.
2. **H. Schubert (1954)**, *Über eine numerische Knoteninvariante*, *Math. Z.* **61**(1), 245–288 — **Verified**.
3. **D. Joyce (1982)**, *A classifying invariant of knots, the knot quandle*, *J. Pure Appl. Algebra* **23**(1), 37–65 — **Verified**.
4. **AIM Minimum Rank–Special Graphs Work Group (2008)**, *Zero forcing sets and the minimum rank of graphs*, *Linear Algebra Appl.* **428**(7), 1628–1648 — **Verified**.
5. **L. H. Kauffman & P. Lopes (2008)**, *On the minimum number of colors for knots*, *Adv. Appl. Math.* **40**(1), 36–53 — **Verified**.
6. **R. Blair, A. Kjuchukova, R. Velazquez, & P. Villanueva (2020)**, *Wirtinger systems of generators of knot groups*, *Comm. Anal. Geom.* **28**(2), 243–262 — **Verified**.
7. **H. J. Piehowski (2026)**, *The Lean Number of a Hypergraph*, `arXiv:2607.14015` [math.CO] — **Verified**.

---

## 4. Live 3-Dimensional Originality Audit

### 4.1 Verbatim Search Queries & Scope
- **Scope**: Live scholarly web search across knot theory (`57K10`), Fox colorings, Wirtinger number, graph/hypergraph zero forcing (`93B07` / `05C50`), and local Mathlib4 (`v4.37.0-rc1`).
- **Verbatim Queries**:
  1. `"Wirtinger number" knot "Fox coloring" OR "zero forcing" OR "seeding" Blair Campisi Taylor Tomova`
  2. `"Wirtinger systems of generators of knot groups" Blair Kjuchukova Velazquez Villanueva journal pages year`
  3. `"Fox coloring" ("Teneva" OR "generating set" OR "independent arcs" OR "minimum number of colors") "bridge number" OR "8_5" OR "Borromean"`
  4. `"2-of-3" OR "two of three" "crossing" "knot" "coloring" OR "hypergraph" "forcing"`
  5. `"On the minimum number of colors for knots" Kauffman Lopes 2008 OR 2009 "Advances in Applied Mathematics" AND "A classifying invariant of knots, the knot quandle" Joyce 1982`
  6. `"A Quick Trip Through Knot Theory" Fox 1962 Fort 120 167 AND "The Lean Number of a Hypergraph" Piehowski "2607.14015"`

### 4.2 Three-Dimensional Originality Verdict
- **Statement Originality (Tier 1 — Flagship Original)**: First definition and complete observability theory of odd-prime symmetric 2-of-3 Fox propagation `symObsNum`: universal odd-prime sandwich $\nu_p \le Z_{\mathrm{Fox}}^{\mathrm{sym}} \le \omega_{\mathrm{Wirt}}$, simultaneous `1 < 2 < 3` separation & sharp char-2 inversion on Borromean, strict bridge-number break on $8_5$ & $8_{20}$, connected-sum exact additivity, and unconditional linear gap $\omega_{\mathrm{Wirt}}(8_5^{\# m}) - Z_{\mathrm{Fox}}^{\mathrm{sym}}(8_5^{\# m}) = m \to \infty$.
- **Proof Originality (Tier 1 — Flagship Original)**: Direct `Quandle.Dihedral p` axiom proofs of Reidemeister I/II/III linear equivalences; closed-union gluing decomposition yielding unconditional lower bounds for BOTH `symObsNum` and `wirtNum` on connected sums; pure-kernel GMP bitmask certification without `native_decide`.
- **Formalization Originality (High — First in Lean 4 / Mathlib4)**: Zero prior knot-diagram, Fox-coloring, Reidemeister-invariance, Wirtinger-number, or symmetric-observability formalizations in Mathlib4; directly enriches Mathlib's `Algebra/Quandle.lean`.

---

## 5. Post-Acceptance Evaluation (Dimensions 3, 4, 5)

- **Dimension 3 — Mathematical Significance & Cross-Domain Depth (`4.9 / 5`)**: Clean, sharp, and self-contained synthesis of knot theory (`57K10`) and linear-system observability (`93B07`) with both qualitative phase breakdown (char 2) and quantitative unbounded asymptotic separation ($m \to \infty$).
- **Dimension 4 — Formalization Engineering & Mathlib Integration (`5.0 / 5`)**: `2,284` LOC compiling in `5.41s` with `0` warnings, `28/28` clean axioms, `0` dead defs, native `Quandle.Dihedral` & `Submodule`/`Module.finrank` integration, and pure-kernel bitmask certificates.
- **Dimension 5 — Reproducibility, Hygiene & Exposition (`5.0 / 5`)**: Outstanding beginner-accessible primer, transparent scope boundary (§5.1), `7/7` verbatim live-verified citations, and exact Standing Rule #4 mirror sync.

---

## 6. Final Verdict

**PASS — Tier 1 Verified Flagship Original** (`P4-01 / 57-2` accepted on first pass; Phase 4 Wave 1 is **`2 / 2` ACCEPTED** — 100% Tier 1 Flagship Original!).
