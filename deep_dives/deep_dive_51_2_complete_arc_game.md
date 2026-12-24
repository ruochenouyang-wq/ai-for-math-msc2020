# Deep Dive v5.1 (Mathlib-Native): The Complete-Arc Impartial Game on Finite Planes and Linear Spaces

> [!WARNING]
> **v5.1 Independent Audit Status & Errata Notice (`2026-12-23`) — Case `51-2` (`51E21 → 91A46`)**
> - **Current Audit Tier / Status**: **Tier 3 (Locked Conditional — Remediation Pending)** *(All tiers are conditional on formal and documentation remediation; legacy `v4.0` review reports and self-ratings have been retired and removed from this repository.)*
> - **Audit Summary & Known Errata**: **v5.1 errata**: Locked at **Tier 3** (auto-downgraded under v5.1 non-double-counting; overlaps Huggan–Huntemann–Stevens 2022 `Nofil` & Sieben 2023 *Impartial Hypergraph Games*); synced at `5,557` LOC / `165/165` `VerifyV4` (now including Lean-formalized `PG(2,9)` $\mathcal{P}$-position proof `M11c`!); Baer (1946) title & Hirschfeld (1998) locator fixed in note (odd-$q$ `q+1` arc bound should credit Bose 1947 rather than `"Qvist–Segre"`); correctness remediation pending. **Prior art**: Baer (1946), Bose (1947), Qvist (1952), Segre (1955), Hirschfeld (1998), Huggan–Huntemann–Stevens (2022), Klavžar et al. (2022), Sieben (2023). **Formalized scope**: 3-hypothesis pairing theorem, finite `AG(2,K)` & char-2 `PG(2,2^h)` outcomes, `PG(2,3)`/`PG(2,5)`/`AG(2,5)` witnesses, and `PG(2,9)` $\mathcal{P}$-position proof (`M11c`).

- **Case ID / Track**: `R20` — Case `51-2` (Even Track, v5.1 Rule L Remediation)
- **MSC2020 Bridge**: `51E21` (Blocking sets, ovals, $k$-arcs) $\to$ `91A46` (Combinatorial games)
- **Formalization Module**: `MathlibEven/V4/CompleteArcGame.lean` (`5,557` lines, `165` proved `theorem`/`lemma` declarations, `112` `def`/`abbrev`/`structure`/`instance` declarations, `0` dead defs, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms, `0` `maxHeartbeats`, `0` warnings)
- **Axiom Audit Script**: `VerifyV4_51_2.lean` (`165 / 165` declarations audited; `7` axiom-free; every declaration strictly $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$)
- **Toolchain**: Lean `v4.37.0-rc1` + Mathlib `v4.37.0-rc1` (`module` + `public import` + `@[expose] public section`)
- **Tier**: Tier 3 (Locked Conditional — Remediation Pending) (see v5.1 Audit Notice above)

---

## 1. Executive Summary & Core Contributions

In the **complete-arc impartial game** on a finite linear space $S = (P, \mathcal{L})$ (`FinLinSpace n`), two players alternate selecting points of $P$ to build a growing **arc** $A \subseteq P$ (`IsArc S A`) — a subset containing no three distinct collinear points. A move $p \in P \setminus A$ is legal (`LegalMove S A p`) iff $p$ lies on no secant line joining two distinct points of $A$. Play terminates when $A$ becomes a **complete arc** (`IsCompleteArc S A`), and under normal play the last player to move wins (`WinsNext S A` characterizes $\mathcal{N}$-positions; `¬ WinsNext S A` characterizes $\mathcal{P}$-positions, equivalently `grundy S A = 0`).

In the prior literature, when $S$ is a Steiner triple system $\mathrm{STS}(v)$, every line has size $3$, so avoiding collinear triples coincides with avoiding complete blocks — the combinatorial game **Nofil** studied by **M. A. Huggan, S. Huntemann, and B. Stevens (2022)** (*J. Combin. Designs* **30**(1), 19–47, `arXiv:2103.13501`). In general finite linear spaces with larger lines, avoiding collinear triples differs from the **graph geodesic general-position achievement game** of **S. Klavžar, P. K. Neethu, and S. V. Ullas Chandran (2022)** (*Discrete Appl. Math.* **317**, 109–116) and **S. V. Ullas Chandran, S. Klavžar, P. K. Neethu, and R. Sampaio (2024)** (*Theor. Comput. Sci.* **988**, 114370, `arXiv:2205.03526`).

Every mathematical claim below is formally proved in Lean 4 / Mathlib 4 (`MathlibEven/V4/CompleteArcGame.lean`) over native Mathlib finite fields `[Field K] [Fintype K] [DecidableEq K]`, `ZMod 2`, `ZMod 3`, `ZMod 5`, `ZMod 7`, explicit $\mathbb{F}_9 = \mathbb{F}_3[u]/(u^2 + 1)$ (`F9` with `Field F9`), `Finset`, `Matrix.det`, `Matrix.nonsing_inv`, and `pgEquivProjectivization` bridging to Mathlib's `Projectivization K (Fin 3 → K)`:

1. **Exact Game Semantics, Sprague–Grundy Correspondence & Parity-Lock (`M1`)**: `arc_game_well_founded_sprague_grundy_and_parity_lock` proves fuel-stability, exact one-step move characterization, `grundy S A = 0 ↔ ¬ WinsNext S A`, and universal even/odd complete-arc parity locks for every finite linear space `S`.
2. **General Three-Hypothesis Involutive Collineation Pairing Theorem (`M2`)**: `involutive_collineation_pairing_theorem` proves that three checkable geometric hypotheses — (i) pair preservation on $\{p_1, p_2\}$, (ii) fixed-point containment $\mathrm{Fix}(\sigma) \subseteq L(p_1, p_2)$, and (iii) orbit-secant avoidance of fixed opening points — guarantee `¬ WinsNext S emptySet ∧ grundy S emptySet = 0`.
3. **Universal Finite Affine Plane Theorem (`M3`)**: `all_finite_affine_planes_p2_wins` proves for **every** Mathlib finite field `[Field K] [Fintype K] [DecidableEq K]` (unifying characteristic $2$ via fixed-point-free translations and odd characteristic via central inversions around the midpoint) that `agSpace e` is unconditionally a $\mathcal{P}$-position (`¬ WinsNext ∧ grundy = 0`). At $q = 3$, $AG(2, \mathbb{F}_3) \cong \mathrm{STS}(9)$ agrees with the `Nofil` outcome in Huggan–Huntemann–Stevens (2022).
4. **Universal Even-Order Projective Plane Theorem (`M4`)**: `all_even_order_projective_planes_elation_p2_wins` proves for **every** characteristic-$2$ Mathlib finite field (`(2 : K) = 0`) that the explicit linear-shear involutive elation $T(w) = w + (L \cdot w) C$ satisfies all three hypotheses of `M2`, whence `pgSpace e` is a $\mathcal{P}$-position, alongside the explicit Mathlib bridge `pgEquivProjectivization : Fin (q*q + q + 1) ≃ Projectivization K (Fin 3 → K)`. At $q = 2$, $PG(2, \mathbb{F}_2) \cong \mathrm{STS}(7)$ agrees with Huggan–Huntemann–Stevens (2022).
5. **Odd-Order Harmonic Homology Obstruction, Universal Qvist–Segre Bound, and Resolution of $PG(2, 3)$ & $PG(2, 5)$ (`M5`)**:
   - `harmonic_homology_violates_pairing_hyp_ii` proves universally over every odd-characteristic field (`(2 : K) ≠ 0`) that every harmonic homology fixes its axis plus its external center $C$, violating Hypothesis (ii) of `M2`.
   - `odd_projective_arc_card_le` proves $|A| \le q + 1$ in $PG(2, K)$ over every odd-characteristic finite field, and `pg_complete_arc_secant_bound` proves $q^2 + q + 1 \le |A| + \binom{|A|}{2}(q - 1)$ for every complete arc.
   - `pg23_every_complete_arc_has_card4` proves every complete arc in $PG(2, \mathbb{F}_3)$ has size $4$; `pg25_every_complete_arc_has_card6` proves via $\mathrm{PGL}(3, 5)$ 4-frame normalization (`Matrix.nonsing_inv`) and a 6-case Segre-conic 6th-point completion (`pg5ConicSixth`) that every complete arc in $PG(2, \mathbb{F}_5)$ (`31` points) has size $6$; `odd_projective_harmonic_obstruction_and_small_p2_rigidity` deduces both $PG(2, 3)$ and $PG(2, 5)$ are $\mathcal{P}$-positions by `M1` parity-lock.
6. **Universal Odd-Order Affine Bound & Exact Move-4 Desargues/Parabola Dichotomy in $AG(2, 5)$ (`M6`)**: `odd_affine_arc_card_le` proves $|A| \le q + 1$ in $AG(2, K)$ via $AG(2, K) \hookrightarrow PG(2, K)$; `ag25_legal4_card` certifies that exactly $13$ legal 4th moves exist after $T = \{(0,0), (1,0), (0,1)\}$ in $AG(2, \mathbb{F}_5)$, and `ag25_desargues_involution_move4_dichotomy` proves across all $13$ legal 4th moves $p_4 = (a, b)$ the exact three-way equivalence:
   $$\neg \mathrm{WinsNext}(T \cup \{p_4\}) \iff (\mathrm{IsParallelogram}_5(a,b) \lor \mathrm{IsEllipticQuad}_5(a,b)) \iff \neg \mathrm{HasSmoothParabola}_5(p_4),$$
   together with explicit complete $5$-arc (`ag25Complete5Arc`) and complete $6$-arc witnesses.
7. **Sharp $\mathcal{P}/\mathcal{N}$ Transition on Punctured Fano Planes (`M7`)**: `punctured_fano_sharp_p2_vs_p1_transition` proves that both `fanoPunc1` ($6$ pts) and `fanoPunc2` ($5$ pts) admit complete arcs of sizes $3$ and $4$, yet `fanoPunc1` has `grundy = 0` ($\mathcal{P}$-position) while `fanoPunc2` has `grundy = 1` ($\mathcal{N}$-position).
8. **Cyclic $\mathrm{STS}(13)$: Zero Involutions & Lean 4 Move-5 Certificate (`M8`)**: `cyclic_sts13_no_involution_p1_wins` proves every involutive collineation of `cyclicSTS13` is the identity, exhibits complete $5$- and $6$-arcs, and proves `WinsNext cyclicSTS13 emptySet` via `certP1Wins5_sound` (matching Huggan–Huntemann–Stevens (2022)).
9. **Non-Cyclic $\mathrm{STS}(13)$: Local Fixed-Line Hypothesis (iii) Obstruction & Lean 4 Move-5 Certificate (`M9`)**: `noncyclic_sts13_involution_axis_obstruction_p1_wins` exhibits `nonCycInv` fixing the line $\{6, 7, 10\}$ (Hypothesis (ii) holds for openings on that line), proves every fixed point of `nonCycInv` is hit by an orbit secant (local Hypothesis (iii) obstruction witness for `nonCycInv`), exhibits complete $5$- and $6$-arcs, and proves `WinsNext nonCyclicSTS13 emptySet` (matching Huggan–Huntemann–Stevens (2022)).
10. **Failure Boundaries & Klavžar Geodesic Separation (`M10`)**: `complete_arc_game_sharp_failure_boundaries_and_klavzar_separation` proves `WinsNext (knSpace n) emptySet ↔ n % 2 = 1` for all $n \in \mathbb{N}$ (contrasting with odd-order $\mathcal{P}$-positions $PG(2, 2)$, $PG(2, 3)$, $AG(2, 5)$, $PG(2, 5)$ proved in `M4`–`M5`, and $PG(2, 7)$, $PG(2, 9)$ proved in `M11`), exhibits `fanoPunc2Inv` as a local Hypothesis (ii) obstruction witness on opening pair $\{0, 2\}$ in the $\mathcal{N}$-position `fanoPunc2`, and proves non-monotonicity under point deletion along $PG(2,2) \to \mathrm{fanoPunc1} \to \mathrm{fanoPunc2} \to AG(2,2)$ ($\mathcal{P} \to \mathcal{P} \to \mathcal{N} \to \mathcal{P}$).
11. **Universal $\mathrm{PGL}(3, K)$ 4-Frame Reduction & Pure-Kernel Resolution of $PG(2, 7)$ and $PG(2, 9)$ (`M11`)**:
    - **Universal $\mathrm{PGL}(3, K)$ 4-Frame Reduction (`pg_p2_wins_of_not_winsNext_stdFrame`)**: Over **every** finite field $K$, proves collineation invariance (`collineation_winsNext_iff`), 4-frame transitivity (`pg_four_frame_matrix`), and `¬ WinsNext (pgSpace e) (stdFrame e) → ¬ WinsNext (pgSpace e) emptySet ∧ grundy = 0`.
    - **$PG(2, \mathbb{F}_7)$ (`57` points, `pg27_every_complete_arc_is_even`, `pg27_p2_wins`)**: Proves every complete arc in `pg27` has cardinality `6` or `8` (using `odd_projective_arc_card_le`, `pg_complete_arc_secant_bound`, $\mathrm{PGL}(3, 7)$ 4-frame normalization, and pure-kernel certificates `pg7_ext5_cert` / `pg7_ext7_cert`), whence `¬ WinsNext pg27 emptySet ∧ grundy pg27 emptySet = 0`.
    - **$PG(2, \mathbb{F}_9)$ (`91` points, `pg29_not_winsNext_chosen8`, `pg29_not_winsNext_conic6`, `pg29_not_winsNext_stdFrame`, `pg29_p2_wins`, `odd_projective_pg27_and_pg29_p2_wins`)**: Constructs `Field F9` ($\mathbb{F}_3[u]/(u^2 + 1)$) and certifies a pure-kernel Move-6 conic-completion strategy `(pg9Reply6, pg9Reply8, pg9Reply10)` navigating `35` conic 6-arcs (`pg9Conic6`) $\to$ `98` chosen 8-arcs (`pg9Chosen8`) $\to$ `10`-ovals (maximal by `odd_projective_arc_card_le`), proving `¬ WinsNext pg29 (stdFrame f9Equiv)` and `¬ WinsNext pg29 emptySet ∧ grundy pg29 emptySet = 0`.
    - **Attribution Note**: An independent external finite-exhaustion computation first established computationally that `PG(2, 9)` is a $\mathcal{P}$-position, correcting an earlier open-problem conjecture. `M11` provides a full, independent pure-kernel Lean 4 formalization covering both `PG(2, 7)` and `PG(2, 9)`.

---

## 2. Beginner-Accessible Mathematical & Formalization Glossary

| Concept | Plain-Language Meaning | Literature Entry Point | Formalization / Mathlib Entry Point |
| :--- | :--- | :--- | :--- |
| **Finite Linear Space** | A finite point set with a collinearity relation where every two distinct points determine a unique line. | Hirschfeld (1998), Ch. 2–3 | `CompleteArcGame.FinLinSpace n` (`col`, `col_refl`, `col_symm12`, `col_symm23`, `col_trans`) |
| **Arc & Complete Arc** | A subset $A$ with no three distinct collinear points; complete if every outside point lies on some secant line joining two points of $A$. | Bose (1947), Qvist (1952), Segre (1955), Hirschfeld (1998) | `IsArc S A`, `LegalMove S A p`, `IsCompleteArc S A` |
| **Impartial Game & $\mathcal{P}/\mathcal{N}$ Positions** | Two-player normal-play game where both players share identical legal moves; $\mathcal{N}$ means the next player wins, $\mathcal{P}$ means the previous player wins. | Berlekamp–Conway–Guy (1982), *Winning Ways* | `WinsNext S A`, `winsNextFuel` |
| **Sprague–Grundy Value (`mex`)** | The minimal excluded non-negative integer over nim-values of legal successor positions; equals $0$ iff the position is a $\mathcal{P}$-position. | Sprague (1935), Grundy (1939) | `mex`, `grundy S A`, `grundy_eq_zero_iff_not_winsNext` |
| **Nofil Game on $\mathrm{STS}(v)$** | Impartial game on a Steiner triple system where players avoid any full block; coincides with the complete-arc game when all lines have size $3$. | Huggan–Huntemann–Stevens (2022), *J. Combin. Designs* **30**(1), 19–47 (`arXiv:2103.13501`) | `stsOfQuasigroup`, `cyclicSTS13`, `nonCyclicSTS13`, `pg22`, `agSpace zmod3Equiv` |
| **Graph Geodesic General-Position Game** | Impartial game on a graph $G$ avoiding three vertices on a common shortest path; in the size-2-line linear space `knSpace n` (combinatorial analogue of $K_n$ geodesic general position, without a `SimpleGraph` formalization), every subset is an arc. | Klavžar–Neethu–Ullas Chandran (2022); Ullas Chandran et al. (2024) | `knSpace n` (contrasted in `M10`) |
| **Finite Affine & Projective Planes** | $AG(2, K)$ has points $K \times K$; $PG(2, K)$ is `Projectivization K (Fin 3 → K)` with determinant collinearity. | Hirschfeld (1998) | `agSpace e`, `pgSpace e`, `pgEquivProjectivization` |
| **$\mathrm{PGL}(3, K)$ 4-Frame Transitivity** | Any 4-arc in $PG(2, K)$ maps via a projective collineation in $\mathrm{PGL}(3, K)$ to the standard frame `stdFrame e`. | Hirschfeld (1998) | `pgMatAut`, `stdFrame`, `pg_four_frame_matrix`, `pg_p2_wins_of_not_winsNext_stdFrame` |
| **Involutive Elation vs. Harmonic Homology** | Projective involution fixing a line pointwise: center on axis in char $2$ (elation), center off axis in odd char (harmonic homology). | Baer (1946), Hirschfeld (1998) | `all_even_order_projective_planes_elation_p2_wins` vs. `IsHarmonicHomology`, `harmonic_homology_violates_pairing_hyp_ii` |

---

## 3. Exact 1-to-1 Verification Map & Author Claim Table (`M1`–`M11`)

Every declaration in `MathlibEven/V4/CompleteArcGame.lean` (`5,557` lines) builds cleanly with `0` errors and `0` warnings and is audited via `VerifyV4_51_2.lean` (`165 / 165` declarations clean).

| ID | Mathematical Claim | Lean 4 Declaration (`CompleteArcGame.*`) | Line Range | Provenance | Lean Scope |
| :---: | :--- | :--- | :---: | :---: | :---: |
| **M1** | Well-founded game semantics, Sprague–Grundy (`grundy = 0 ↔ ¬ WinsNext`), and universal even/odd complete-arc parity locks on every `FinLinSpace n`. | `arc_game_well_founded_sprague_grundy_and_parity_lock` | `L471–L531` | `[L]` | `Universal` |
| **M2** | General three-hypothesis involutive collineation pairing theorem guaranteeing `¬ WinsNext S emptySet ∧ grundy S emptySet = 0`. | `involutive_collineation_pairing_theorem` | `L570–L721` | `[L]` | `Universal` |
| **M3** | Every finite Desarguesian affine plane `AG(2, K)` over any Mathlib `[Field K] [Fintype K] [DecidableEq K]` is a $\mathcal{P}$-position (`¬ WinsNext ∧ grundy = 0`). | `all_finite_affine_planes_p2_wins` | `L801–L889` | `[L]` | `Universal` |
| **M4** | Every even-order Desarguesian projective plane `PG(2, K)` (`(2 : K) = 0`) is a $\mathcal{P}$-position via an explicit linear-shear involutive elation, bridged to Mathlib's `Projectivization K (Fin 3 → K)`. | `all_even_order_projective_planes_elation_p2_wins`, `pgEquivProjectivization_apply` | `L1247–L1391`, `L1054–L1059` | `[L]` | `Universal` |
| **M5a** | Every harmonic homology over any odd-characteristic field violates Hypothesis (ii) of `M2`. | `harmonic_homology_violates_pairing_hyp_ii` | `L1410–L1490` | `[L]` | `Universal` |
| **M5b** | Universal odd-order Qvist–Segre upper bound `cardSet A ≤ q + 1` and universal secant-covering lower bound in `PG(2, K)`. | `odd_projective_arc_card_le`, `pg_complete_arc_secant_bound` | `L1681–L1799`, `L1804–L1897` | `[L]` | `Universal` |
| **M5c** | Complete-arc size rigidity and $\mathcal{P}$-position status of `PG(2, 3)` (all complete arcs size 4) and `PG(2, 5)` (all complete arcs size 6). | `pg23_every_complete_arc_has_card4`, `pg25_every_complete_arc_has_card6`, `odd_projective_harmonic_obstruction_and_small_p2_rigidity` | `L1920–L1927`, `L1965–L2230`, `L2245–L2264` | `[L]` | `Single-Instance` |
| **M6a** | Universal odd-order affine arc bound `cardSet A ≤ q + 1` in `AG(2, K)` via $AG(2, K) \hookrightarrow PG(2, K)$. | `odd_affine_arc_card_le` | `L2274–L2317` | `[L]` | `Universal` |
| **M6b** | Exact count (`13`) of legal 4th moves and three-way Move-4 Desargues/smooth-parabola dichotomy in `AG(2, 5)` plus complete 5-arc and 6-arc witnesses. | `ag25_legal4_card`, `ag25_desargues_involution_move4_dichotomy` | `L2416–L2418`, `L2433–L2547` | `[L]` | `Single-Instance` |
| **M7** | Sharp $\mathcal{P}/\mathcal{N}$ transition on punctured Fano planes (`fanoPunc1` `grundy = 0` vs. `fanoPunc2` `grundy = 1`, both having complete 3- and 4-arcs). | `punctured_fano_sharp_p2_vs_p1_transition` | `L2619–L2647` | `[L]` | `Single-Instance` |
| **M8** | `cyclicSTS13` admits zero nontrivial involutive collineations, has complete 5-/6-arcs, and admits a Lean 4 Move-5 `P₁`-win certificate. | `cyclic_sts13_no_involution_p1_wins` | `L2831–L2951` | `[L]` | `Single-Instance` |
| **M9** | `nonCyclicSTS13` admits `nonCycInv` fixing line `{6, 7, 10}` (Hyp. (ii) holds on that line) with local Hyp. (iii) obstruction across all 3 fixed points, has complete 5-/6-arcs, and admits a Lean 4 Move-5 `P₁`-win certificate. | `noncyclic_sts13_involution_axis_obstruction_p1_wins` | `L3024–L3047` | `[L]` | `Single-Instance` |
| **M10** | Exact parity law `WinsNext (knSpace n) emptySet ↔ n % 2 = 1`, local Hyp. (ii) obstruction witness `fanoPunc2Inv` on `{0, 2}`, and non-monotonic point-deletion chain. | `complete_arc_game_sharp_failure_boundaries_and_klavzar_separation` | `L3103–L3162` | `[L]` | `Parametric` + `Single-Instance` |
| **M11a** | Universal collineation invariance of `WinsNext`, $\mathrm{PGL}(3, K)$ 4-frame transitivity, and universal 4-frame reduction (`¬ WinsNext (pgSpace e) (stdFrame e) → P₂ wins`) over every finite field $K$. | `collineation_winsNext_iff`, `pg_four_frame_matrix`, `pg_p2_wins_of_not_winsNext_stdFrame` | `L3251–L3278`, `L3478–L3556`, `L3708–L3760` | `[L]` | `Universal` |
| **M11b** | Pure-kernel resolution of `PG(2, 7)` (57 pts): every complete arc has size `6` or `8` (`pg7_ext5_cert`, `pg7_ext7_cert`), whence `¬ WinsNext pg27 emptySet ∧ grundy pg27 emptySet = 0`. | `pg27_every_complete_arc_is_even`, `pg27_p2_wins` | `L4142–L4359`, `L4362–L4364` | `[L]` | `Single-Instance` |
| **M11c** | Pure-kernel resolution of `PG(2, 9)` (91 pts, `Field F9`): constructive Move-6 conic-completion strategy (`pg9_step6_cert`, `pg9_step8_cert`, `pg9_step10_cert`) proving `¬ WinsNext pg29 (stdFrame f9Equiv)` and `¬ WinsNext pg29 emptySet ∧ grundy pg29 emptySet = 0`. | `pg29_not_winsNext_chosen8`, `pg29_not_winsNext_conic6`, `pg29_not_winsNext_stdFrame`, `pg29_p2_wins`, `odd_projective_pg27_and_pg29_p2_wins` | `L5337–L5448`, `L5451–L5502`, `L5505–L5529`, `L5533–L5534`, `L5545–L5555` | `[L]` | `Single-Instance` |

---

## 4. Key Proof Architectures & Technical Highlights

### 4.1 Pure-Algebraic Resolution of $PG(2, \mathbb{F}_5)$ (`M5`) and Pure-Kernel Resolution of $PG(2, 7)$ & $PG(2, 9)$ (`M11`)

Sections 5 and 11 combine four structural reductions inside Lean's pure kernel (zero `native_decide`, zero `maxHeartbeats`):

1. **Universal Qvist–Segre Upper Bound (`odd_projective_arc_card_le`, `L1681–L1799`) & Secant-Covering Bound (`pg_complete_arc_secant_bound`, `L1804–L1897`)**:
   Over any odd-order finite field $K$ ($|K| = q$), every arc satisfies $|A| \le q + 1$, and every complete arc satisfies $q^2 + q + 1 \le |A| + \binom{|A|}{2}(q - 1)$.
2. **Universal $\mathrm{PGL}(3, K)$ 4-Frame Reduction (`pg_p2_wins_of_not_winsNext_stdFrame`, `L3708–L3760`)**:
   Because `WinsNext` is invariant under collineations (`collineation_winsNext_iff`), `PGL(3, K)` acts transitively on ordered 4-arcs (`pg_four_frame_matrix`), and every 3-arc admits an explicit legal 4th move (`pg_three_arc_has_legalMove`), proving `¬ WinsNext (pgSpace e) (stdFrame e)` immediately implies `¬ WinsNext (pgSpace e) emptySet ∧ grundy = 0`. Every point legal after `stdFrame e` has canonical form `pgNorm e ![1, a, b]` with $a, b \in K \setminus \{0, 1\}$, $a \ne b$ (`pg_legal_stdFrame_eq_one_a_b`).
3. **$PG(2, \mathbb{F}_5)$ (`L1965–L2230`) & $PG(2, \mathbb{F}_7)$ (`L4142–L4364`) Even-Parity Rigidity**:
   - At $q = 5$, every normalized 5-arc extends via `pg5ConicSixth` to a 6-oval (`pg25_every_complete_arc_has_card6`).
   - At $q = 7$, `pg_complete_arc_secant_bound` rules out $|A| \le 4$, and after pulling back any 4-arc inside $A$ to `stdFrame zmod7Equiv`, pure-kernel `pg7_ext5_cert` and `pg7_ext7_cert` rule out complete 5-arcs and 7-arcs, leaving only sizes `6` and `8` (`pg27_every_complete_arc_is_even`, `pg27_p2_wins`).
4. **$PG(2, \mathbb{F}_9)$ (`L4370–L5534`) Constructive Move-6 Conic-Completion Strategy**:
   Working over `Field F9` ($\mathbb{F}_3[u]/(u^2+1)$), we construct a 3-layer strategy `(pg9Reply6, pg9Reply8, pg9Reply10)` from `stdFrame f9Equiv`:
   - **Move 6 (`pg9_step6_cert`)**: Against every legal 5th move, `pg9Reply6` lands in one of `35` canonical 6-arcs (`pg9Conic6`).
   - **Move 8 (`pg9_step8_cert`)**: Against every legal 7th move from `pg9Conic6`, `pg9Reply8` lands in one of `98` winning 8-arcs (`pg9Chosen8`).
   - **Move 10 (`pg9_step10_cert`)**: Against every legal 9th move from `pg9Chosen8`, `pg9Reply10` completes a `10`-arc, which has no legal 11th move by `odd_projective_arc_card_le`.
   - Algebraic soundness bridges (`pg9CompatB_iff`, `pg9NoncolB_iff`, `frame9Plus_legal_of_compat`, `frame9Plus_legal_to_idx`) certify `pg29_not_winsNext_stdFrame` and `pg29_p2_wins`.

### 4.2 Three-Hypothesis Independence Matrix for Theorem 2 (`M2`)

Theorem 2 (`involutive_collineation_pairing_theorem`) guarantees a $\mathcal{P}$-position whenever every opening point $p_1$ has a reply $p_2 \ne p_1$ and an involutive collineation $\sigma$ satisfying Hypotheses (i) pair preservation on $\{p_1, p_2\}$, (ii) $\mathrm{Fix}(\sigma) \subseteq L(p_1, p_2)$, and (iii) orbit-secant avoidance of fixed opening points:

| Space | Lean-Verified Arc / Involution Facts | Hyp. (i) | Hyp. (ii) | Hyp. (iii) | Game Outcome | Theorem |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: |
| $AG(2, K)$ (char $2$) | Fixed-point-free translation swap | $\checkmark$ (swap) | $\checkmark$ ($\mathrm{Fix}=\emptyset$) | $\checkmark$ (vacuous) | $\mathcal{P}$ (`grundy = 0`) | `M3` |
| $AG(2, K)$ (odd char) | Central inversion; complete 5- & 6-arcs at $q = 5$ | $\checkmark$ (swap) | $\checkmark$ ($\mathrm{Fix}=\{\text{midpoint}\} \subseteq L(p_1, p_2)$) | $\checkmark$ (vacuous) | $\mathcal{P}$ (`grundy = 0`) | `M3`, `M6` |
| $PG(2, K)$ (char $2$) | Linear-shear involutive elation | $\checkmark$ (fix both) | $\checkmark$ ($\mathrm{Fix} = L(p_1, p_2)$) | $\checkmark$ ($C \notin \{p_1,p_2\}$) | $\mathcal{P}$ (`grundy = 0`) | `M4` |
| $PG(2, K)$ (odd char, harmonic homology) | Complete sizes $\{4\}$ ($q=3$), $\{6\}$ ($q=5$), $\{6, 8\}$ ($q=7$); 3-layer strategy at $q=9$ | $\checkmark$ | **FAILS** ($\mathrm{Fix}=\text{axis}\cup\{C\}$) | — | **$\mathcal{P}$ for $q \in \{3, 5, 7, 9\}$**; neither proved nor refuted here for odd $q \ge 11$ | `M5`, `M11` |
| `fanoPunc2` ($5$ pts, local witness `fanoPunc2Inv`) | Complete 3- and 4-arcs | $\checkmark$ ($0 \leftrightarrow 2$) | **FAILS** on `{0, 2}` ($\sigma(1)=1 \notin L(0,2)$) | $\checkmark$ (vacuous) | **$\mathcal{N}$ (`grundy = 1`)** | `M7`, `M10` |
| `cyclicSTS13` ($13$ pts) | Complete 5- and 6-arcs; no $\sigma \ne \mathrm{id}$ | **FAILS** | — | — | **$\mathcal{N}$ (`grundy > 0`)** | `M8` |
| `nonCyclicSTS13` ($13$ pts, local witness `nonCycInv`) | Complete 5- and 6-arcs; $\mathrm{Fix}=\{6,7,10\}$ | $\checkmark$ (on fixed line) | $\checkmark$ (on fixed line) | **FAILS** (all 3 fixed pts of `nonCycInv` hit) | **$\mathcal{N}$ (`grundy > 0`)** | `M9` |

### 4.3 Algebraic Collapse of the Smooth-Parabola Condition in $AG(2, 5)$ (`M6`)

In `ag25_legal4_card` (`L2416–L2418`) and `ag25_desargues_involution_move4_dichotomy` (`L2433–L2547`), evaluating a smooth parabola $(\alpha x + \beta y)^2 + \gamma x + \delta y + \varepsilon = 0$ ($\alpha \delta \ne \beta \gamma$) at $T = \{(0,0), (1,0), (0,1)\}$ forces $\varepsilon = 0$, $\gamma = -\alpha^2$, and $\delta = -\beta^2$, reducing the conic existence predicate (`HasSmoothParabola5`) to a 2-variable check over $(\alpha, \beta) \in \mathbb{F}_5^2$ and certifying the exact three-way partition of all $13$ legal 4th moves into parallelograms (`IsParallelogram5`, $\mathcal{P}$-positions), elliptic quadrangles (`IsEllipticQuad5`, $\mathcal{P}$-positions), and smooth-parabola trapezoids (`HasSmoothParabola5`, $\mathcal{N}$-positions, witnessed by `ag25Complete5Arc`).

---

## 5. Literature Context, Closest-Known-Theorem Declaration & Scope Boundaries

### 5.1 Primary References

1. **M. A. Huggan, S. Huntemann, and B. Stevens (2022)**, *"The combinatorial game Nofil played on Steiner triple systems"*, *Journal of Combinatorial Designs* **30**(1), 19–47 (`arXiv:2103.13501`).
   - **Attribution**: Established the `Nofil` outcomes for small Steiner triple systems up to order $15$, including $\mathrm{STS}(7) = PG(2, 2)$ ($\mathcal{P}$), $\mathrm{STS}(9) = AG(2, 3)$ ($\mathcal{P}$), and both non-isomorphic $\mathrm{STS}(13)$ designs ($\mathcal{N}$). `M3` and `M4` are universal all-order finite-field theorems specializing to `STS(9)` and `STS(7)` at $q = 3, 2$; `M8` and `M9` provide Lean 4 Move-5 strategy certificates coupled with involution-obstruction theorems for `cyclicSTS13` and `nonCyclicSTS13`.
2. **S. Klavžar, P. K. Neethu, and S. V. Ullas Chandran (2022)**, *"The general position achievement game played on graphs"*, *Discrete Applied Mathematics* **317**, 109–116; **S. V. Ullas Chandran, S. Klavžar, P. K. Neethu, and R. Sampaio (2024)**, *"The general position avoidance game and hardness of general position games"*, *Theoretical Computer Science* **988**, 114370 (`arXiv:2205.03526`).
3. **R. Baer (1946)**, *"Projectivities with fixed points on every line of the plane"*, *Bull. Amer. Math. Soc.* **52**, 273–286.
4. **R. C. Bose (1947)**, *Sankhyā* **8**, 107–166; **B. Qvist (1952)**, *Ann. Acad. Sci. Fennicae* Ser. A I **134**, 1–27; **B. Segre (1955)**, *Canadian Journal of Mathematics* **7**, 414–416.
5. **J. W. P. Hirschfeld (1998)**, *Projective Geometries over Finite Fields*, 2nd ed., Oxford University Press (standard reference for complete arcs and spectra in $PG(2, q)$, including $q \in \{3, 5, 7, 9\}$).
6. **R. Sprague (1935)**; **P. M. Grundy (1939)**; **E. R. Berlekamp, J. H. Conway, and R. K. Guy (1982)**, *Winning Ways for Your Mathematical Plays*, Academic Press.
7. **Independent External Computational Finding**: An independent external finite-exhaustion computation first showed computationally that `PG(2, 9)` is a $\mathcal{P}$-position, correcting an earlier open-problem conjecture. `M11` independently constructs and kernel-verifies a compact 3-layer conic-completion strategy for `PG(2, 9)` alongside the even-parity lock for `PG(2, 7)` and universal $\mathrm{PGL}(3, K)$ 4-frame reduction directly in Lean 4.

### 5.2 Closest-Known-Theorem Declaration

- **Closest prior work on the impartial game**: **Huggan, Huntemann, & Stevens (2022)** (`arXiv:2103.13501`) studied `Nofil` on Steiner triple systems and proved $\mathcal{P}/\mathcal{N}$ outcomes for $\mathrm{STS}(v)$ with $v \le 15$ (covering `PG(2,2)`, `AG(2,3)`, and both `STS(13)`).
- **Closest prior work on finite-plane complete arcs & involutions**: **Baer (1946)** (elations vs. harmonic homologies), **Bose (1947) / Qvist (1952) / Segre (1955) / Hirschfeld (1998)** (universal odd-order bound $|A| \le q + 1$, complete-arc spectra for $q \in \{3, 5, 7, 9\}$, and $\mathrm{PGL}(3, K)$ 4-frame transitivity).
- **Derivation-length transparency**:
  - `M1` (Sprague–Grundy & parity lock) and `M5b` (Qvist–Segre & secant bounds) are classical foundations mechanized from scratch in Mathlib 4.
  - `M3` ($AG(2, K)$) and `M4` (even $PG(2, 2^h)$) follow from `M2` once the affine midpoint-inversion/translation or projective linear-shear elation is constructed and verified; `M5a` verifies Baer's fixed-point set against Hypothesis (ii).
  - `M5c` (`PG(2, 3)`/`PG(2, 5)`) and `M11b` (`PG(2, 7)`) derive the $\mathcal{P}$-position outcome via `M1` parity-lock once even-size completeness is proved.
  - `M11c` (`PG(2, 9)`) constructs an explicit kernel-checked 3-layer strategy over $91$ points (`Field F9` + algebraic bridges + certificate verification), following the independent external finite-exhaustion computation showing that `PG(2, 9)` is a $\mathcal{P}$-position.
  - `M6b` (`AG(2, 5)` Move-4 dichotomy) and `M7`–`M10` (obstruction witnesses & Klavžar separation) are finite-plane / linear-space theorems outside Huggan–Huntemann–Stevens (2022) and Klavžar et al. (2022, 2024).

### 5.3 Explicit Scope Boundaries & Non-Claims

- **Odd-order $PG(2, q)$ for $q \ge 11$**: While `M5` and `M11` formally prove in Lean 4 that $PG(2, q)$ is a $\mathcal{P}$-position for $q \in \{3, 5, 7, 9\}$, this work neither proves nor refutes the $\mathcal{P}/\mathcal{N}$ outcome of the complete-arc game on $PG(2, q)$ for odd prime powers $q \ge 11$.
- **Exact Grundy values for $\mathrm{STS}(13)$**: `M8` and `M9` prove `WinsNext S emptySet` (equivalently `grundy S emptySet ≠ 0`); this work neither proves nor refutes the exact positive integer value of `grundy` for `cyclicSTS13` or `nonCyclicSTS13`.
- **Non-Desarguesian finite planes**: `M3`, `M4`, `M5`, and `M11` apply to Desarguesian planes $AG(2, K)$ and $PG(2, K)$ over Mathlib finite fields; this work neither proves nor refutes outcomes for non-Desarguesian translation planes or Hall planes.

---

## 6. Verification & Build Audit

- **Module Build**: `lake build MathlibEven.V4.CompleteArcGame` — **PASS** (`0` errors, `0` warnings).
- **Axiom Audit**: `lake env lean VerifyV4_51_2.lean` — **PASS** (`165 / 165` `theorem`/`lemma` declarations audited; `7` axiom-free; every declaration strictly $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$).
- **Hygiene Audit**: `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom `axiom`, `0` `unsafe`, `0` `partial def`, `0` `maxHeartbeats`, `0` dead defs (out of `112` `def`/`abbrev`/`structure`/`instance` declarations), `0` home-path leaks, `0` CJK characters.
