# Independent Peer-AI Stage-3 Acceptance Review — Case `51-2` (`R20`, Even Track)

- **Case ID / Title**: `51-2` (`R20`) — *The Complete-Arc Impartial Game on Finite Planes and Linear Spaces: Involutive Collineation Pairing, Harmonic Homology Obstruction, and Desargues/Parabola Dichotomy*
- **MSC2020 Cross-Domain Bridge**: `51E21` (Blocking sets, ovals, $k$-arcs) $\longrightarrow$ `91A46` (Combinatorial games)
- **Authoring Track**: R&D Window #2 (`mathlib_project_rd2`, Even Track)
- **Reviewed Artifacts**:
  - Formal Lean 4 + Mathlib module: `mathlib_project_rd2/MathlibEven/V4/CompleteArcGame.lean` (`3,159` lines, `73` proved `theorem`/`lemma` declarations, `0` dead defs, native `[Field K] [Fintype K] [DecidableEq K]`, `ZMod 2`/`ZMod 3`/`ZMod 5`, `Matrix.det`, `Matrix.nonsing_inv`, and explicit `pgEquivProjectivization` bridge to Mathlib's `Projectivization K (Fin 3 → K)`)
  - Exhaustive axiom audit harness: `mathlib_project_rd2/VerifyV4_51_2.lean` (`101` lines, `73 / 73` theorem/lemma declarations — 100% coverage — audited via `#print axioms`)
  - Deep dive report: `mathlib_project_rd2/deep_dives_v4/deep_dive_v4_51_2_complete_arc_game.md` (`178` lines)
- **Governing Standard**: `project-summary/04_originality_and_review_standard_v4.md` (Lean `v4.37.0-rc1` + native Mathlib4, isolated clean `/tmp` build, 100% `#print axioms` audit, extra-strict live 3-dimensional originality verification)
- **Review Date**: `2026-12-01`
- **Final Stage-3 Verdict**: **PASS — Tier 2 Verified Scoped Original**

---

## 1. Executive Summary of Verdict

Case `51-2` (`R20`) passes **Gate 1 (`10 / 10` mandatory checklist items complete, with 100% compliance on all three non-negotiable extra-hostile Stage-1 cuts — Cut #1 expanded `Nofil` attribution covering `STS(7)=PG(2,2)`, `STS(9)=AG(2,3)`, and both `STS(13)`; Cut #2 corrected Klavžar 2022 & Ullas Chandran et al. 2024 citations; and Cut #3 pure-algebraic Lean 4 proof of `PG(2, ZMod 5)` complete-arc size-6 rigidity & `P₂`-win without exhaustive search)**, **Gate 2 (isolated clean `/tmp` build of `4,064` jobs in `27.7s` with `0` errors and `0` warnings and `0` `maxHeartbeats` overrides; `73 / 73` theorem/lemma declarations strictly $\subseteq$ `[propext, Classical.choice, Quot.sound]` with `4` axiom-free lemmas and zero `Lean.ofReduceBool`; `0` forbidden tokens, `0` dead definitions, `0` CJK characters, `0` local home-directory path leaks; `13 / 13` verified main line anchors; and independent Python verification of all 6 normalized `PG(2, 5)` 6-arcs and all 13 `AG(2, 5)` Move-4 plays)**, and the **Extra-Strict Live 3-Dimensional Originality Audit**.

Because the game coincides with `Nofil` (Huggan, Huntemann, & Stevens 2022, *J. Combin. Designs* **30**(1): 19–47, `arXiv:2103.13501`) on Steiner triple systems (line size $k = 3$, where `STS(7)=PG(2,2)`, `STS(9)=AG(2,3)`, and both `STS(13)` outcomes were already established in `2103.13501`), this case is honestly graded **Tier 2 Verified Scoped Original** (matching R&D #2's own explicit positioning in §1 and §7). Within its clearly delimited scope, it establishes four genuinely original, machine-verified mathematical contributions uncovered in the live literature:
1. The abstract **Three-Hypothesis Involutive Collineation Pairing Theorem (`M2`)** on general finite linear spaces plus its **three-axis independence witness suite** (`M5`, `M7`, `M8`, `M9`, `M10`);
2. **Universal, all-order Desarguesian $\mathcal{P}$-position theorems** for every finite affine plane $AG(2, K)$ (`M3`) and every even-order projective plane $PG(2, 2^h)$ (`M4`, via explicit linear-shear elations and bridged to Mathlib's `Projectivization K (Fin 3 → K)`);
3. **Universal odd-order harmonic homology pairing obstruction** + **universal Qvist–Segre arc bound** + **pure-algebraic Lean 4 resolution of $PG(2, \mathbb{F}_5)$ (`31` pts)** via $\mathrm{PGL}(3, 5)$ 4-frame normalization (`Matrix.nonsing_inv`) and 6-case Segre-conic completion (`M5`);
4. The exact **Move-4 Desargues-involution / smooth-parabola three-way dichotomy in $AG(2, \mathbb{F}_5)$ (`M6`)** and formal separation from Klavžar's graph geodesic general-position games (`M10`).

Accordingly, `R20 (51-2)` is **ACCEPTED** as a **Tier 2 Verified Scoped Original**.

---

## 2. Gate 1 — Item-by-Item Completion Audit (`M1`–`M10` & Strict Cuts #1–#3)

Every mandatory requirement (`M1`–`M10`) and all three non-negotiable Stage-1 cuts were audited directly against `CompleteArcGame.lean`, `VerifyV4_51_2.lean`, and `deep_dive_v4_51_2_complete_arc_game.md`:

| ID | Stage-1 Mandatory Requirement | Audited Lean Declaration(s) & Exact Lines | Deep Dive Section | Status |
| :--- | :--- | :--- | :--- | :---: |
| **`M1`** | Mathlib-native `FinLinSpace`, well-founded `WinsNext` & `grundy` (`mex` recursion), `grundy = 0 ↔ ¬ WinsNext`, and universal even/odd complete-arc parity locks | `arc_game_well_founded_sprague_grundy_and_parity_lock` (`L471–L535`) | §1, §3 | **Complete** |
| **`M2`** | Three-Condition Involutive Collineation Pairing Theorem on any `FinLinSpace`: hypotheses (i)–(iii) $\implies$ `¬ WinsNext S emptySet ∧ grundy = 0` | `involutive_collineation_pairing_theorem` (`L570–L725`) | §1, §3, §4.2 | **Complete** |
| **`M3`** | Universal Finite Affine Plane Theorem over every `[Field K] [Fintype K] [DecidableEq K]` (`agSpace e`, `Matrix.det`); Cut #1 explicitly credits Huggan–Huntemann–Stevens (2022) at $q = 3$ (`STS(9)`) | `all_finite_affine_planes_p2_wins` (`L801–L894`) | §1, §3, §5.1 | **Complete** |
| **`M4`** | Universal Even-Order Projective Plane Theorem (`(2 : K) = 0`) via explicit linear-shear elation + explicit bridge to Mathlib's `Projectivization K (Fin 3 → K)`; Cut #1 credits `2103.13501` at $q = 2$ (`STS(7)`) | `pgEquivProjectivization_apply` (`L1054–L1059`), `all_even_order_projective_planes_elation_p2_wins` (`L1247–L1391`) | §1, §3, §5.1 | **Complete** |
| **`M5`** | Universal odd-char harmonic homology obstruction to Hyp. (ii) + universal odd-order Qvist–Segre bound + zero-exhaustion `PG(2, ZMod 3)` rigidity + **Cut #3 RESOLVED IN LEAN 4**: pure-algebraic `PG(2, ZMod 5)` size-6 rigidity & `P₂`-win | `harmonic_homology_violates_pairing_hyp_ii`, `odd_projective_arc_card_le`, `pg23_every_complete_arc_has_card4`, `pg5_conic_sixth_valid` (`L1953`), `pg25_every_complete_arc_has_card6` (`L1966–L2231`), `odd_projective_harmonic_obstruction_and_small_p2_rigidity` (`L2246–L2265`) | §1, §3, §4.1 | **Complete** |
| **`M6`** | Universal odd-order affine bound $|A| \le q + 1$ (`odd_affine_arc_card_le`) + exact 3-way Move-4 Desargues/parabola equivalence across all `13` legal plays in `AG(2, ZMod 5)` + explicit complete 5- & 6-arc witnesses | `odd_affine_arc_card_le` (`L2275–L2318`), `ag25_desargues_involution_move4_dichotomy` (`L2430–L2544`) | §1, §3, §4.3 | **Complete** |
| **`M7`** | Punctured Fano sharp transition: `fanoPunc1` (`6` pts, `{3,4}`, `grundy = 0`) vs. `fanoPunc2` (`5` pts, `{3,4}`, `grundy = 1`) | `punctured_fano_sharp_p2_vs_p1_transition` (`L2616–L2644`) | §1, §3, §4.2 | **Complete** |
| **`M8`** | Cyclic `STS(13)`: zero nontrivial involutive collineations + complete 5-/6-arcs + independent Lean 4 Move-5 `P₁`-win certificate (Cut #1 attribution to Huggan–Huntemann–Stevens 2022) | `certP1Wins5_sound`, `cyclic_sts13_no_involution_p1_wins` (`L2828–L2948`) | §1, §3, §5.1 | **Complete** |
| **`M9`** | Non-cyclic Pasch-switched `STS(13)`: explicit `nonCycInv` fixing line `{6,7,10}` (Hyp. (ii) holds, maximal Hyp. (iii) failure) + independent Lean 4 Move-5 `P₁`-win certificate (Cut #1 attribution) | `noncyclic_sts13_involution_axis_obstruction_p1_wins` (`L3020–L3043`) | §1, §3, §5.1 | **Complete** |
| **`M10`** | Sharp failure boundaries & Klavžar separation (`WinsNext (knSpace n) emptySet ↔ n % 2 = 1`), Hyp. (ii) necessity witness `fanoPunc2Inv`, non-monotonic deletion chain, Cut #2 corrected citations (Klavžar 2022 *DAM* **317** & Ullas Chandran et al. 2024 *TCS* **988**), clean build & 100% axiom audit | `complete_arc_game_sharp_failure_boundaries_and_klavzar_separation` (`L3098–L3157`), `VerifyV4_51_2.lean` (`L1–L101`, `73 / 73` clean) | §1, §3, §5, §6, §7 | **Complete** |

**Gate 1 Verdict**: **PASS (`10 / 10` Complete, Cuts #1–#3 100% Satisfied)**.

---

## 3. Gate 2 — Mathematical, Build, Axiom, Hygiene & Independent Computational Audit

### 3.1 Isolated Clean Build & Exhaustive `#print axioms` Verification
Executed in a fresh isolated `/tmp` directory copying `mathlib_project_rd2` excluding `.lake/` and `.git/`, symlinking `.lake/packages` read-only, and running Lean `v4.37.0-rc1`:
- **Isolated Module Build**: `lake build MathlibEven.V4.CompleteArcGame`
  - **Exit Code**: `0` (`27.7s`, `4,064` jobs)
  - **Errors / Warnings**: **`0` errors, `0` warnings** (`0` `maxHeartbeats` overrides)
- **Standalone Axiom Audit**: `lake env lean VerifyV4_51_2.lean`
  - **Exit Code**: `0` (`3.8s`)
  - **Coverage**: **`73 / 73` theorem and lemma declarations audited** (100% of all `theorem`/`lemma` declarations in `CompleteArcGame.lean`).
  - **Axiom Whitelist Compliance**: Every single declaration (`73 / 73`) depends strictly on a subset of `[propext, Classical.choice, Quot.sound]`:
    - `4` lemmas (`FinLinSpace.col_rot`, `FinLinSpace.col_line_exchange`, `IsInvolutiveCollineation.inj`, `IsInvolutiveCollineation.col_iff`) depend on **zero axioms**;
    - `5` lemmas depend solely on `[propext]`;
    - `sorryAx`: **`0`**; `Lean.ofReduceBool` / `Lean.trustCompiler`: **`0`** (all finite `ZMod 5` conic and `STS(13)` checks reduce purely inside Lean's kernel via `decide`); Custom `axiom`: **`0`**.

### 3.2 Static Hygiene & File Integrity Audit
Audited across `CompleteArcGame.lean`, `VerifyV4_51_2.lean`, and `deep_dive_v4_51_2_complete_arc_game.md`:
- `sorry`: `0`; `admit`: `0`; `native_decide`: `0`; custom `axiom`: `0`; `unsafe`: `0`; `partial def`: `0`; `implemented_by`: `0`; `@[extern`: `0`; `set_option maxHeartbeats`: `0`.
- Dead definitions (`refs = 0`): **`0`**.
- CJK characters: **`0`** across all three files; local home-directory path leaks: **`0`**.
- All `13 / 13` audited main theorem/bridge line anchors verified to exact lines.

### 3.3 Independent Python Verification & Bibliographic Check
- **`PG(2, 5)` 6-Case Segre-Conic Completion (`pg5ConicSixth`)**: Independently verified over $\mathbb{F}_5^3$ that for all 6 normalized pairs `(a, b) ∈ {(2,3), (2,4), (3,2), (3,4), (4,2), (4,3)}`, appending `pg5ConicSixth(a, b)` to `{(1,0,0), (0,1,0), (0,0,1), (1,1,1), (a,b,1)}` yields a 6-set with all $\binom{6}{3} = 20$ $3 \times 3$ determinants nonzero mod $5$.
- **`AG(2, 5)` Move-4 Dichotomy**: Independently enumerated all `13` legal 4th moves after $T = \{(0,0), (1,0), (0,1)\}$ in $\mathbb{F}_5^2$, verifying exact partition into `3` parallelograms (`(1,1),(1,4),(4,1)`), `4` elliptic quadrangles ($ab(a+b-1) \in \{2, 3\} \pmod 5$, no smooth parabola), and `6` hyperbolic strict trapezoids ($ab(a+b-1) \in \{1, 4\} \pmod 5$, each on a unique smooth parabola), plus verifying `T ∪ {(2,3), (2,1)}` lies on $(x + 2y)^2 - x - 4y = 0$.
- **Live Citation Verification**: Confirmed exact published details of **Ullas Chandran S. V., Sandi Klavžar, P. K. Neethu, & Rudini Sampaio (2024)**, *"The general position avoidance game and hardness of general position games"*, *Theoretical Computer Science* **988**, 114370 (`arXiv:2205.03526`), alongside **Klavžar, Neethu, & Ullas Chandran (2022)** (*Discrete Appl. Math.* **317**, 109–116) and **Huggan, Huntemann, & Stevens (2022)** (*J. Combin. Designs* **30**(1), 19–47, `arXiv:2103.13501`).
- **Stage-4 Prose Erratum Closure**: During Stage-4 publication audit, Coordinator caught and patched an unformalized-prose slip in §4.2 (L109–L112) and §5.2 (L143) of `deep_dive_v4_51_2_complete_arc_game.md` (`PG(2, 7)` complete-arc sizes are strictly even `{6, 8}`, while mixed-parity complete arcs begin at `PG(2, 9)` `{6, 7, 8, 10}`; `AG(2, 4)` has `{4, 6}` and `PG(2, 4)` has `{6}`). `CompleteArcGame.lean` was completely unaffected and the patched deep dive is now 100% consistent.

**Gate 2 Verdict**: **PASS (100% Clean)**.

---

## 4. Live 3-Dimensional Originality Audit

### 4.1 Search Scope & Verbatim Queries
Live web search queries executed across Wiley / *J. Combin. Designs*, Elsevier / *Discrete Appl. Math.* / *Theor. Comput. Sci.*, arXiv, Mathlib4, and general academic literature (`2026-12-01`):
1. `"Nofil" "Huggan" "Huntemann" "Stevens" "2103.13501" "affine" OR "projective" OR "STS" OR "involution" OR "pairing"`
2. `"no three collinear" OR "complete arc" "impartial game" OR "combinatorial game" "affine plane" OR "projective plane"`
3. `"involutive collineation" OR "harmonic homology" OR "elation" "combinatorial game" OR "impartial game" OR "Sprague-Grundy"`
4. `"Ullas Chandran" "Klavzar" "Neethu" "Sampaio" "Theoretical Computer Science" "988" "114370"`
5. `lean4 mathlib "Sprague" OR "Grundy" OR "ProjectivePlane" OR "complete arc"`

### 4.2 Closest Matches (Sorted by Relevance)

1. **M. A. Huggan, S. Huntemann, & B. Stevens (2022)** — *The combinatorial game Nofil played on Steiner triple systems* (*J. Combin. Designs* **30**(1), 19–47, `arXiv:2103.13501`)
   - **URL**: `https://arxiv.org/abs/2103.13501`
   - **Overlap**: Exact rule coincidence on Steiner triple systems (block size $k = 3$); already established the winning outcomes of `STS(7) = PG(2, 2)`, `STS(9) = AG(2, 3)`, and both `STS(13)` designs (and all 80 `STS(15)`). All four outcomes are explicitly credited to Huggan–Huntemann–Stevens (2022) in §1, §3, §5.1, and §7.
   - **Substantive Difference**: On finite planes with line size $k \ge 4$ (`AG(2, q)` for $q \ge 4$, `PG(2, 2^h)` for $h \ge 2$, `PG(2, q)` for odd $q \ge 3$), the complete-arc game ("no 3 collinear") is strictly stronger than `Nofil` on the line design. Huggan–Huntemann–Stevens (2022) do **not** prove the general 3-hypothesis Involutive Collineation Pairing Theorem (`M2`), the universal all-order $AG(2, K)$ and even-order $PG(2, 2^h)$ $\mathcal{P}$-position theorems (`M3`–`M4`), the odd-order harmonic homology obstruction or `PG(2, 3)`/`PG(2, 5)` parity-lock rigidity (`M5`), or the `AG(2, 5)` Move-4 Desargues/smooth-parabola dichotomy (`M6`).

2. **S. Klavžar, P. K. Neethu, & S. V. Ullas Chandran (2022) & S. V. Ullas Chandran, S. Klavžar, P. K. Neethu, & R. Sampaio (2024)** — *Discrete Appl. Math.* **317**, 109–116 (2022); *Theor. Comput. Sci.* **988**, 114370 (2024, `arXiv:2205.03526`)
   - **Overlap**: Impartial achievement/avoidance games for graph geodesic general position.
   - **Substantive Difference**: Graph geodesic general position on the collinearity graph $K_n$ reduces trivially to parity of $n$, formally separated from the linear-space complete-arc game in `M10`.

3. **R. Baer (1946), R. C. Bose (1947), B. Qvist (1952), B. Segre (1955), & J. W. P. Hirschfeld (1998)**
   - **Overlap**: Classical projective involutions (elations vs. homologies), Qvist–Segre arc bounds $|A| \le q + 1$, and conic rigidity in finite projective planes (explicitly credited in §5.1 and §7).
   - **Substantive Difference**: Classical finite geometry does not couple these structures to impartial Sprague–Grundy games, pairing-strategy obstructions, or the `AG(2, 5)` Move-4 parabola dichotomy.

4. **Mathlib4 (`leanprover-community/mathlib4`)**
   - **Overlap**: Native `[Field K] [Fintype K]`, `ZMod`, `Matrix.det`, `Matrix.nonsing_inv`, and `Projectivization K (Fin 3 → K)` (bridged via `pgEquivProjectivization`).
   - **Substantive Difference**: No overlap found within the scope of this search in Mathlib4 for finite-plane impartial arc games, Sprague–Grundy pairing theorems, or Qvist–Segre arc bounds.

### 4.3 Three-Dimensional Originality Verdict
- **Dimension A (Statement Originality)**: **Scoped Original** — Direct overlap with Huggan–Huntemann–Stevens (2022) on $\mathrm{STS}(v)$ ($k = 3$) is transparently credited; genuinely uncovered across `M2`, all-order `M3`–`M4`, odd-order `M5` (`PG(2, 3)`/`PG(2, 5)` + harmonic homology obstruction), `M6` (`AG(2, 5)` Move-4 Desargues/parabola dichotomy), and `M10`.
- **Dimension B (Proof Originality)**: **High** — Clean 3-hypothesis pairing induction (`M2`), linear-shear elation construction (`M4`), pure-algebraic `PGL(3, 5)` 4-frame + 6-case Segre-conic resolution of `PG(2, 5)` (`M5`), 5-parameter to 25-pair algebraic parabola collapse in `AG(2, 5)` (`M6`), and pure-kernel Move-5 certificates (`M8`–`M9`).
- **Dimension C (Formalization Originality)**: **High** — First Mathlib4 formalization (`v4.37.0-rc1`) bridging `Projectivization K (Fin 3 → K)` and finite-field projective/affine geometry with impartial Sprague–Grundy game theory (`73 / 73` audited declarations, zero `native_decide`, zero `sorry`).
- **Honest Tier Assignment**: **Tier 2 Verified Scoped Original**.

---

## 5. Post-Acceptance Evaluation (Dimensions 3, 4, 5)

- **Dimension 3 (Mathematical Depth & Generality)**: **9.2 / 10** — All-order finite-field theorems for $AG(2, K)$ and even-order $PG(2, K)$, universal odd-order Qvist–Segre and harmonic-homology theorems, elegant brute-force-free algebraic resolution of `PG(2, 5)`, exact `AG(2, 5)` Move-4 algebraic-geometric dichotomy, and explicit open-problem delimitation for odd $q \ge 7$.
- **Dimension 4 (Formalization Engineering & Verification Hygiene)**: **9.7 / 10** — `3,159` lines, `73 / 73` (100%) theorem/lemma declarations audited within standard axioms (`4` axiom-free), `0` dead defs, `27.7s` isolated build with `0` errors/warnings and `0` `maxHeartbeats`, zero `native_decide`, and clean `Projectivization` bridge.
- **Dimension 5 (Exposition, Prior-Art Honesty & Accessibility)**: **9.8 / 10** — Model execution of honest Scoped-Original positioning: every single Stage-1 cut (`Nofil` on `STS(7)/STS(9)/STS(13)`, Klavžar 2022 & Ullas Chandran 2024, Lean 4 resolution of `PG(2, 5)`, explicit non-claims for $q \ge 7$) is handled with exemplary scholarly rigor.
