# Independent Peer-AI Stage-3 Acceptance Review — Case `16-1` (`R16`, Even Track)

- **Case ID / Title**: `16-1` (`R16`) — *Frobenius Defect, Hankel-Asymmetry Nakayama Operator, and Peirce–Cartan Bottlenecks for Weighted Finite Automata*
- **MSC2020 Cross-Domain Bridge**: `16L60` (Quasi-Frobenius and Frobenius rings/algebras; Nakayama automorphisms; Peirce–Cartan idempotent decompositions) $\longrightarrow$ `68Q70` (Algebraic theory of languages and weighted finite automata; Hankel matrices & syntactic algebras)
- **Authoring Track**: R&D Window #2 (`mathlib_project_rd2`, Even Track)
- **Reviewed Artifacts**:
  - Formal Lean 4 + Mathlib module: `mathlib_project_rd2/MathlibEven/V4/FrobeniusWfaDefect.lean` (`3,556` lines, `117` top-level declarations: `10` main theorems `M1`–`M9b` + `54` supporting lemmas + `53` definitions/structures)
  - Standalone axiom audit harness: `mathlib_project_rd2/VerifyV4_16_1.lean` (`90` lines, `64 / 64` theorem/lemma declarations audited)
  - Deep dive report: `mathlib_project_rd2/deep_dives_v4/deep_dive_v4_16_1_frobenius_wfa_defect.md` (`176` lines)
- **Governing Standard**: `project-summary/04_originality_and_review_standard_v4.md` (Lean `v4.37.0-rc1` + native Mathlib4, isolated clean `/tmp` build, 100% `#print axioms` audit, live 3-dimensional originality verification)
- **Review Date**: `2026-12-01`
- **Final Stage-3 Verdict**: **PASS — Tier 1 Verified Flagship Original**

---

## 1. Executive Summary of Verdict

Case `16-1` (`R16`) passes **Gate 1 (`10 / 10` mandatory checklist items complete)**, **Gate 2 (isolated clean `/tmp` build of `4,082` jobs in `14.7s` with `0` errors and `0` warnings; `64 / 64` theorem/lemma declarations strictly $\subseteq$ `[propext, Classical.choice, Quot.sound]`; `0` forbidden tokens, `0` dead definitions, `0` CJK characters, `0` local path leaks; 100% prose-vs-Lean consistency and independent Python exact verification of all combinatorial/finite-field rank claims)**, and the **Live 3-Dimensional Originality Audit**.

The formalization establishes a genuine, quantitative cross-domain theory connecting Frobenius algebra theory (`16L60`) to weighted finite automata (`68Q70`) via the **Frobenius defect** $\delta(A, \lambda) = d - \mathrm{rank}_K(B_\lambda)$. Classical pillars (Fliess 1974, Reutenauer 1980, Berstel–Reutenauer 2010, Nakayama 1939, Lam 1999, Wood 1999, Rota 1964, Spiegel–O'Donnell 1997, Khovanov 2020, Im–Khovanov 2022–2023) are explicitly and honestly delimited in §5 of the deep dive without overclaiming. Five substantive, tightly integrated results stand genuinely uncovered in the live literature and Mathlib4:
1. The universal **Peirce–Cartan Hankel-rank cap and Frobenius-defect imbalance lower bound** (`M4`), paired with its exact zero-imbalance failure boundary on $K(K_2^{\mathrm{loop}})/J^2$ (`M9a`);
2. The closed-form **all-$n \ge 1$, arbitrary-field exact defect formula** $\delta_{\min}(T_n(K)) = \lfloor n^2/4 \rfloor$ with explicit $I_{\lfloor (n+1)^2/4 \rfloor}$-certified syntactic attainment (`M5`);
3. The **general finite-poset minimal–maximal syntactic faithfulness characterization** coupled with the poset Peirce–Cartan rank cap $\sum_{z \in P} \min(|\!\downarrow z|, |\!\uparrow z|)$ (`M6`);
4. The **ring-general (`[CommRing K]`) Hankel-asymmetry Nakayama operator** $N = G_{\mathrm{inv}} B_\lambda^\top$ and **WFA transition-matrix intertwining law** $M_a N^\top = N^\top M_{\nu(a)}$ (`M3`), realized by the infinite-order quantum exterior WFA family (`M7`) and order-$3$ cyclic quiver / simple $M_2(K)$ witnesses (`M8`);
5. The **characteristic-sensitive $\mathbb{F}_2$ vs. $|K| \ge 3$ syntactic-rank phase transition on $K_{3,1,3}$** (`M9b`), proving exact Peirce-cap saturation ($\mathrm{rank} = 10, \delta_{\min} = 12$) over every field with $|K| \ge 3$ (`ℚ`, `ZMod 3`) versus a strict universal syntactic ceiling $\mathrm{rank}_{\mathbb{F}_2}(B_\lambda) \le 9$ and exact attainment $\delta_{\min} = 13 > 12$ over `ZMod 2`.

Accordingly, `R16 (16-1)` is **ACCEPTED** as a **Tier 1 Verified Flagship Original**.

---

## 2. Gate 1 — Item-by-Item Completion Audit (`M1`–`M10`)

Every mandatory requirement from the Stage-1 clearance packet (`M1`–`M10`) was audited directly against `FrobeniusWfaDefect.lean`, `VerifyV4_16_1.lean`, and `deep_dive_v4_16_1_frobenius_wfa_defect.md`:

| ID | Stage-1 Mandatory Requirement | Audited Lean Declaration(s) & Exact Lines | Deep Dive Section | Status |
| :--- | :--- | :--- | :--- | :---: |
| **`M1`** | Mathlib-native `Matrix.rank` bridge (`HasRankLe ↔ Matrix.rank ≤ r`), rank–nullity $\dim \ker_L = \dim \ker_R = \delta$, radical-to-syntactic hierarchy $\ker_L, \ker_R \subseteq I_{\mathrm{syn}}$, and commutative collapse over arbitrary `[Field K]` | `HasRankLe` (`L65`), `hasRankLe_iff_rank_le` (`L69–L122`), `leftKerSubmodule` (`L418`), `rightKerSubmodule` (`L423`), `InSyntacticIdeal` (`L455`), `IsSyntactic` (`L459`), `rank_nullity_and_syntactic_kernel_hierarchy` (`L484–L531`) | §1, §3, §4.1 | **Complete** |
| **`M2`** | Frobenius collapse dichotomy (`IsFrobeniusPair ↔ rank = d ↔ δ = 0 ↔ ker_L = ⊥ ↔ ker_R = ⊥`; commutative `IsSyntactic ↔ IsFrobeniusPair`) + regular WFA Hankel block factorization $H_{P,Q} = \Phi_P B_\lambda \Psi_Q^\top$ and spanning rank attainment | `WFA` (`L536`), `algRegularWFA` (`L552`), `hankelBlock` (`L591`), `IsFrobeniusPair` (`L596`), `frobenius_collapse_dichotomy_and_wfa_hankel_identity` (`L609–L701`) | §1, §3, §4.1 | **Complete** |
| **`M3`** | Explicit Hankel-asymmetry Nakayama operator $N = G_{\mathrm{inv}} B_\lambda^\top$, bijective algebra automorphism $\nu(x) = Nx$, twisted cyclicity $\lambda(xy) = \lambda(y\nu(x))$, WFA transition intertwining $M_a N^\top = N^\top M_{\nu(a)}$, and symmetry equivalence $B_\lambda = B_\lambda^\top \iff N = 1$ | `hankel_asymmetry_nakayama_and_wfa_intertwining` (`L715–L810`), generalized to arbitrary `[CommRing K]` with zero `Classical.choose` / excluded middle in user proof | §1, §3, §4.2 | **Complete** |
| **`M4`** | Universal Peirce–Cartan dimension-imbalance lower bound for any complete orthogonal idempotent family $\{e_m\}$: $B_\lambda = \sum_m M_{e_m} B_\lambda L_{e_m}$, $\mathrm{rank}(B_\lambda) \le \sum_m \min(l_m, r_m)$, $2\delta \ge \sum_m |l_m - r_m|$ over arbitrary `[Field K]` | `IsCompleteOrthIdempotents` (`L815`), `orth_proj_rank_sum` (`L842–L893`), `peirce_cartan_imbalance_lower_bound` (`L904–L980`) | §1, §3, §4.3 | **Complete** |
| **`M5`** | Exact closed-form all-$n \ge 1$ defect formula for upper-triangular algebras $T_n(K)$ over every `[Field K]`: $\dim = n(n+1)/2$, rank cap $\lfloor (n+1)^2/4 \rfloor$, universal $\delta \ge \lfloor n^2/4 \rfloor$, and syntactic attainment via `antiDiagLam n` | `posetDim_fin` (`L1536`), `tn_peirce_sum` (`L1569–L1606`), `antiDiagLam` (`L1607`), `upper_triangular_exact_defect_all_n` (`L1620–L1764`) | §1, §3, §4.3 | **Complete** |
| **`M6`** | General finite-poset incidence algebra $I(P, K)$ (`[Fintype P] [PartialOrder P]`): exact two-sided syntactic faithfulness iff criterion, minimal–maximal pair characterization, poset Peirce–Cartan cap/bound, plus tight non-chain `VPoset` ($\dim 5$, cap $3$, $\delta = 2$) and `B2Poset` ($\dim 9$, cap $6$, $\delta = 3$) witnesses | `posetAlg` (`L1025–L1150`), `posetAlg_peirce_ranks` (`L1227–L1369`), `posetAlg_isSyntactic_iff` (`L1439–L1531`), `poset_general_criterion` (`L1825–L1944`), `poset_incidence_algebra_syntactic_criterion_and_peirce_bound` (`L1956–L2052`) | §1, §3, §4.3 | **Complete** |
| **`M7`** | Quantum exterior algebra $\Lambda_q(K^2)$ ($q \neq 0$): Frobenius ($\delta = 0$), exact $N_q = \mathrm{diag}(1, q^{-1}, q, 1)$, explicit WFA generator intertwinings, symmetry iff $q = 1$; over native `ℚ`, exact order $2$ at $q = -1$ and infinite order at $q = 2$ ($\forall k \ge 1, N_2^k \neq 1$) | `quantumExtAlg` (`L2066`), `qExtGramInv`, `qExtNakayamaMat`, `quantum_exterior_infinite_order_nakayama_wfa` (`L2212–L2302`) | §1, §3 | **Complete** |
| **`M8`** | Cyclic order-3 Nakayama quiver algebra $K(\widetilde{A}_2)/J^2$ ($\delta = 0$, $N \neq 1, N^2 \neq 1, N^3 = 1$) and simple $M_2(K)$ separation ($\lambda_{\mathrm{tr}}$ symmetric Frobenius vs. syntactic $\lambda_{00}$ with $\mathrm{rank} = 2, \delta = 2$) | `quiverJ2Alg` (`L2318–L2537`), `cyclicNak3Alg` (`L2643`), `mat2Alg`, `cyclic_nakayama_order3_and_m2_non_frobenius_functional` (`L2715–L2823`) | §1, §3 | **Complete** |
| **`M9a`** | Zero-imbalance obstruction boundary on $K(K_2^{\mathrm{loop}})/J^2$: balanced Cartan ranks $3 = 3$ (zero imbalance), universal $\mathrm{rank}(B_\lambda) \le 4$ ($\delta \ge 2$), exact syntactic attainment at $\mathrm{rank} = 4, \delta_{\min} = 2$ | `k2LoopAlg` (`L2837`), `k2Loop_rank_le_four`, `k2Loop_isSyntactic_lamStar`, `radical_square_zero_imbalance_failure_boundary` (`L2932–L3035`) | §1, §3 | **Complete** |
| **`M9b`** | Characteristic-sensitive $K_{3,1,3}$ poset boundary ($\dim = 22$, Peirce cap $= 10$): exact saturation ($\mathrm{rank} = 10, \delta = 12$) over every `[Field K]` with $c \notin \{0, 1\}$ (`ℚ`, `ZMod 3`), vs. universal syntactic ceiling $\mathrm{rank} \le 9$ ($\delta \ge 13$) and exact attainment ($\mathrm{rank} = 9, \delta_{\min} = 13$) over `ZMod 2` | `K313Poset` (`L3054`), `lamK313Large`, `k313Sub10Inv`, `k313_sub10_mul_inv` (`L3159–L3236`), `k313_large_field_attainment`, `lamK313F2`, `k313Sub9Inv`, `poset_k313_f2_vs_large_field_sharp_boundary` (`L3303–L3554`) | §1, §3, §4.4 | **Complete** |
| **`M10`** | Clean isolated build (`0` errors/warnings), 100% `#print axioms` coverage, 0 hygiene defects, complete beginner-friendly 100% English deep dive with explicit prior-art cuts (Fliess 1974, Reutenauer 1980, Berstel–Reutenauer 2010, Nakayama 1939, Lam 1999, Wood 1999, Rota 1964, Spiegel–O'Donnell 1997, Khovanov 2020, Im–Khovanov 2022–2023) | `VerifyV4_16_1.lean` (`L1–L90`, `64 / 64` declarations audited), `deep_dive_v4_16_1_frobenius_wfa_defect.md` (`L1–L176`) | §2, §5, §6, §7 | **Complete** |

**Gate 1 Verdict**: **PASS (`10 / 10` Complete, `0` Partially Complete, `0` Incomplete)**.

---

## 3. Gate 2 — Mathematical, Build, Axiom, Hygiene & Independent Computational Audit

### 3.1 Isolated Clean Build & Exhaustive `#print axioms` Verification
Executed in a fresh isolated `/tmp` directory copying `mathlib_project_rd2` excluding `.lake/` and `.git/`, symlinking `.lake/packages` read-only, and running Lean `v4.37.0-rc1`:
- **Isolated Module Build**: `lake build MathlibEven.V4.FrobeniusWfaDefect`
  - **Exit Code**: `0` (`14.7s`, `4,082` jobs)
  - **Errors / Warnings**: **`0` errors, `0` warnings**
- **Standalone Axiom Audit**: `lake env lean VerifyV4_16_1.lean`
  - **Exit Code**: `0` (`2.5s`)
  - **Coverage**: **`64 / 64` theorem and lemma declarations audited** (100% of all `theorem`/`lemma` declarations in `FrobeniusWfaDefect.lean`, comprising all `10` main theorems `M1`–`M9b` and all `54` supporting lemmas).
  - **Axiom Whitelist Compliance**: Every single declaration (`64 / 64`) depends strictly on a subset of `[propext, Classical.choice, Quot.sound]`:
    - `sorryAx`: **`0`**
    - `Lean.ofReduceBool` / `Lean.trustCompiler`: **`0`**
    - Custom `axiom`: **`0`**
  - **Transparency Check on `M3`**: Verified directly in `L715–L810` and `VerifyV4_16_1.lean` (`L10–L13`) that `hankel_asymmetry_nakayama_and_wfa_intertwining` is generalized to arbitrary `[CommRing K]` and uses pure algebraic calculation with zero `Classical.choose` / `by_contra` / excluded middle in user proof code, with `Classical.choice` entering `#print axioms` solely via Mathlib's `BigOperators` (`Finset.sum`) infrastructure. The deep dive (§3, §4.2) discloses this transparently.

### 3.2 Static Hygiene & File Integrity Audit
Audited across `FrobeniusWfaDefect.lean`, `VerifyV4_16_1.lean`, and `deep_dive_v4_16_1_frobenius_wfa_defect.md`:
- `sorry`: `0`; `admit`: `0`; `native_decide`: `0`; custom `axiom`: `0`; `unsafe`: `0`; `partial def`: `0`; `set_option maxHeartbeats`: `0`.
- Dead top-level definitions (`refs = 0`): **`0`** (`117 / 117` declarations live).
- CJK characters: **`0`** across all three files.
- Local home-directory path leaks or legacy drafting identifiers (`route_16`, `Batch`): **`0`** across all three files.

### 3.3 Statement, Quantifier, Notation & Independent Python Audit
- **Direct Lean-vs-Prose Check**: Audited `FinAlg`, `rightMulMat`, `leftMulMat`, `gramMat`, `frobeniusDefect`, and all 10 main theorem signatures (`M1` `L484–L515`, `M2` `L609–L645`, `M3` `L715–L730`, `M4` `L904–L914`, `M5` `L1620–L1627`, `M6` `L1956–L1983`, `M7` `L2212–L2226`, `M8` `L2715–L2726`, `M9a` `L2932–L2942`, `M9b` `L3303–L3322`).
  - Confirmed exact agreement between row-vector right multiplication `rightMulMat` ($M_a$, $x \mapsto x a$) and column-vector left multiplication `leftMulMat` ($L_a$, $y \mapsto a y$), matching both the intertwining law $M_a N^\top = N^\top M_{\nu(a)}$ (`M3`, `L729`) and the Peirce block decomposition $B_\lambda = \sum_m M_{e_m} B_\lambda L_{e_m}$ (`M4`, `L912`).
  - Confirmed every theorem hypothesis is non-vacuous and every `#L` line reference in §2, §3, §4 of the deep dive matches the exact Lean line numbers.
- **Independent Python Exact Verification**:
  - Verified $\dim T_n = n(n+1)/2$, $\sum_{m=0}^{n-1} \min(m+1, n-m) = \lfloor (n+1)^2/4 \rfloor$, and $\delta_{\min}(T_n) = \lfloor n^2/4 \rfloor$ for all $1 \le n \le 20$.
  - Verified poset dimensions, Peirce caps, and minimal defects for `VPoset` ($\dim = 5$, cap $= 3$, $\delta = 2$), `B2Poset` ($\dim = 9$, cap $= 6$, $\delta = 3$), and `K313Poset` ($\dim = 22$, cap $= 10$, $\delta = 12$).
  - Verified $\det\begin{pmatrix} 1 & 1 & 1 \\ 1 & c & 1 \\ 1 & 1 & c \end{pmatrix} = (c - 1)^2$ over $\mathbb{Q}$ and $\mathbb{F}_3$ (nonzero iff $c \neq 1$).
  - Exhaustively computed the exact $\mathbb{F}_2$-rank over all $2^7 = 128$ assignments to the free entries of the $4 \times 4$ middle Peirce block `blk .p3` of $K_{3,1,3}$ subject to the `M6` minimal–maximal condition $\lambda(p_i, p_j) = 1$ ($i \in \{0,1,2\}, j \in \{4,5,6\}$), confirming maximum rank $= 3$ (yielding total rank $\le 1+1+1+3+1+1+1 = 9$ and $\delta_{\min} = 13 > 12$).

**Gate 2 Verdict**: **PASS (100% Clean)**.

---

## 4. Live 3-Dimensional Originality Audit

### 4.1 Search Scope & Verbatim Queries
Live web search queries executed across arXiv, MathSciNet/zbMATH-indexed literature, Springer/Elsevier/CUP/AMS publications, and Mathlib4 repositories (`2026-12-01`):
1. `"Frobenius defect" OR "Peirce" "Hankel" "weighted finite automata" OR "syntactic algebra"`
2. `"incidence algebra" "Hankel" OR "syntactic ideal" OR "bilinear form" "minimal" "maximal" poset`
3. `"Nakayama automorphism" "weighted finite automata" OR "Hankel matrix" intertwining`
4. `"Topological theories and automata" "Im" "Khovanov" Frobenius syntactic`
5. `"syntactic algebra" "Frobenius" "weighted automata" Reutenauer Fliess`
6. `site:leanprover-community.github.io "Frobenius" "Nakayama" OR "incidence algebra" OR "weighted finite automata"`
7. `"upper triangular" "associative bilinear form" "rank" "n^2/4" OR "(n+1)^2/4"`

### 4.2 Closest Matches (Sorted by Relevance)

1. **M. S. Im & M. Khovanov (2022–2023)** — *Topological theories and automata*
   - **URL**: `https://arxiv.org/abs/2202.13398` (see also M. Khovanov, *Universal construction of topological theories in two dimensions*, `https://arxiv.org/abs/2007.03361`, 2020)
   - **Exact Location**: Sections 2–4 (universal construction from evaluation functionals on 1D cobordisms / free monoids, syntactic quotients, and Frobenius/commutative semiring automata).
   - **Overlap**: Bridges finite-dimensional associative/Frobenius algebras, bilinear evaluation pairings, and finite-state / weighted automata via syntactic quotients.
   - **Substantive Difference**: Focuses on universal TQFT constructions in the commutative/Frobenius (or Boolean/semiring) regime where the bilinear pairing is nondegenerate on the quotient. Does **not** define or lower-bound the quantitative non-Frobenius gap $\delta(A, \lambda) = \dim(A) - \mathrm{rank}_K(B_\lambda)$ on a fixed syntactic algebra, does **not** prove the Peirce–Cartan dimension-imbalance bound (`M4`), the exact all-$n$ $T_n(K)$ formula (`M5`), the finite-poset minimal–maximal syntactic criterion (`M6`), the non-symmetric WFA Nakayama intertwining law (`M3`/`M7`), or the $\mathbb{F}_2$ vs. $|K| \ge 3$ phase transition on $K_{3,1,3}$ (`M9b`).
   - **Verification Status**: Verified via abstract/published overview; inner technical details beyond the main bridge theorems are `To Be Verified` if deep-cited, though the core scope boundary is unambiguous.

2. **C. Reutenauer (1980) & J. Berstel & C. Reutenauer (2010/2011)** — *Séries formelles et algèbres syntactiques* (*J. Algebra* **66**(2), 448–483, 1980); *Noncommutative Rational Series with Applications* (CUP, 2010/2011), Ch. 2; **M. Fliess (1974)**, *Matrices de Hankel* (*J. Math. Pures Appl.* (9) **53**, 197–222)
   - **URL**: `https://doi.org/10.1016/0021-8693(80)90097-6` / `https://doi.org/10.1017/CBO9780511975240`
   - **Exact Location**: Reutenauer (1980) §§1–3; Berstel–Reutenauer (2010) Ch. 2 (Hankel matrix rank and syntactic algebras of rational series).
   - **Overlap**: Foundational definitions of Hankel matrices, Fliess's rank theorem, two-sided syntactic ideals $I_{\mathrm{syn}}(S)$, and syntactic algebras $\mathcal{A}_S$ (captured in `M1`/`M2` as the formal foundation).
   - **Substantive Difference**: Explicitly credited as classical prior art in §5 of the deep dive and **not** claimed original. These sources do not formulate the Peirce–Cartan Cartan-imbalance bound (`M4`), the exact $T_n(K)$ minimal defect (`M5`), the finite-poset incidence algebra syntactic/Peirce theorem (`M6`), the Hankel-asymmetry Nakayama WFA intertwining (`M3`/`M7`), or the finite-field $K_{3,1,3}$ separation (`M9b`).

3. **T. Nakayama (1939), T. Y. Lam (1999), & J. A. Wood (1999)** — *On Frobeniusean algebras. I* (*Ann. of Math.* **40**(3), 611–633, 1939); *Lectures on Modules and Rings* (GTM 189, Springer, 1999, §§16, 21); *Duality for modules over finite rings and applications to coding theory* (*Amer. J. Math.* **121**(3), 555–575, 1999)
   - **URL**: `https://doi.org/10.2307/1968946` / `https://doi.org/10.1007/978-1-4612-0525-8` / `https://doi.org/10.1353/ajm.1999.0024`
   - **Exact Location**: Lam (1999) §16 (Frobenius rings, associative bilinear forms, Nakayama automorphisms) & §21 (Peirce decompositions of idempotents).
   - **Overlap**: Classical theory of Frobenius algebras, Nakayama automorphisms, and Peirce decompositions of finite-dimensional algebras.
   - **Substantive Difference**: Classical theory characterizes the nondegenerate ($\delta = 0$) regime and module/coding dualities; it does not connect Peirce–Cartan imbalances to Hankel rank defects in WFA realization (`M4`, `M5`, `M6`, `M9a`, `M9b`) nor derive the ring-general WFA transition-matrix intertwining law $M_a N^\top = N^\top M_{\nu(a)}$ (`M3`, `M7`).

4. **G.-C. Rota (1964) & E. Spiegel & C. J. O'Donnell (1997)** — *On the foundations of combinatorial theory I* (*Z. Wahrsch. Verw. Gebiete* **2**, 340–368, 1964); *Incidence Algebras* (Marcel Dekker / CRC Press, 1997)
   - **URL**: `https://doi.org/10.1007/BF00531932`
   - **Exact Location**: Ideal structure and algebraic properties of finite-poset incidence algebras $I(P, K)$.
   - **Overlap**: Underlying algebra $I(P, K)$ and two-sided ideal structure via interval relations.
   - **Substantive Difference**: Neither source couples the minimal–maximal syntactic faithfulness characterization of linear functionals on $I(P, K)$ with the Peirce–Cartan Hankel-rank cap $\sum_{z \in P} \min(|\!\downarrow z|, |\!\uparrow z|)$ (`M6`), the all-$n$ exact $\lfloor n^2/4 \rfloor$ defect of $T_n(K)$ (`M5`), or the $\mathbb{F}_2$ vs. $|K| \ge 3$ syntactic-rank obstruction on $K_{3,1,3}$ (`M9b`).

5. **Mathlib4 (`leanprover-community/mathlib4`)**
   - **Overlap**: Native `Matrix.rank`, `Fintype`, `PartialOrder`, `ℚ`, `ZMod p`, `LinearMap.finrank_range_add_finrank_ker`, and `BigOperators`.
   - **Substantive Difference**: No overlap found within the scope of this search in Mathlib4 for Frobenius defects, weighted finite automata Hankel factorizations, ring-general Nakayama intertwining operators, Peirce–Cartan Hankel-rank bottlenecks, finite-poset incidence algebra syntactic criteria, or the $K_{3,1,3}$ finite-field phase transition.

### 4.3 Three-Dimensional Originality Verdict
- **Dimension A (Statement Originality)**: **High (Uncovered)** — No overlap found within the scope of this search for the unified Frobenius-defect quantitative theory (`M4`, `M5`, `M6`, `M9a`, `M9b`) or the ring-general WFA Nakayama intertwining law (`M3`, `M7`).
- **Dimension B (Proof Originality)**: **High** — Clean factorization bridge (`HasRankLe ↔ Matrix.rank`), projection rank-sum Peirce inequality (`M4`), well-founded `downCard`/`upCard` descent for general finite posets (`M6`), explicit identity-submatrix attainment for all $n$ (`M5`), and explicit rank-$3$ middle-block decomposition over `ZMod 2` vs. explicit parametric inverse over $|K| \ge 3$ (`M9b`).
- **Dimension C (Formalization Originality)**: **High** — First Mathlib4 formalization (`v4.37.0-rc1`) bridging `16L60` and `68Q70` over arbitrary `[Field K]` / `[CommRing K]` and arbitrary `[Fintype P] [PartialOrder P]`, with `64 / 64` kernel-verified declarations and zero `native_decide` or `sorry`.
- **Honest Tier Assignment**: **Tier 1 Verified Flagship Original**.

---

## 5. Post-Acceptance Evaluation (Dimensions 3, 4, 5)

- **Dimension 3 (Mathematical Depth & Generality)**: **9.5 / 10** — Arbitrary-field / arbitrary-ring theorems (`[Field K]`, `[CommRing K]`), arbitrary-size $T_n(K)$ for all $n \ge 1$, arbitrary finite posets `[Fintype P] [PartialOrder P]`, infinite-order Nakayama dynamics over $\mathbb{Q}$, and a genuinely surprising characteristic-sensitive finite-field phase transition ($\mathbb{F}_2$ vs. $|K| \ge 3$) on $K_{3,1,3}$ (`M9b`) showing the Peirce–Cartan bound can fail to be syntactically attainable purely due to field cardinality.
- **Dimension 4 (Formalization Engineering & Verification Hygiene)**: **9.7 / 10** — `3,556` lines, `117 / 117` live declarations (`0` dead defs), `64 / 64` audited theorems/lemmas strictly within standard axioms, `0` errors/warnings in isolated build (`14.7s`), `0` `maxHeartbeats` overrides, and clean native Mathlib integration (`Matrix.rank`, `PartialOrder`, `ℚ`, `ZMod 2`, `ZMod 3`).
- **Dimension 5 (Exposition, Prior-Art Honesty & Accessibility)**: **9.6 / 10** — Exemplary 100% English deep dive with a complete beginner-friendly glossary mapping every concept to both textbook references and exact Mathlib/file entry points, exact 1-to-1 `M1`–`M10` line-anchor table, transparent axiom disclosure on `M3`, and thorough, non-defensive prior-art cuts across all four adjacent literatures.
