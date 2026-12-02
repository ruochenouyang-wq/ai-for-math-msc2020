# Independent Peer-AI Stage-3 Acceptance Review — Case `47-2` (`R26`, Final Even-Track Case)

- **Case ID / Title**: `47-2` (`R26`) — *Hilbert–Schmidt and $\ell^1$ Hyperreflexivity of Finite CSL Algebras: Operator-Norm Inversion, Ordinal-Sum Calculus, Kronecker Tensor Subadditivity, and Sperner Integrality Gaps*
- **MSC2020 Cross-Domain Bridge**: `47L35` (Volterra algebras, nest algebras, CSL algebras) $\longrightarrow$ `06A07` (Combinatorics of partially ordered sets) / `05C70` (Biclique covers)
- **Authoring Track**: R&D Window #2 (`mathlib_project_rd2`, Final Even-Track Case)
- **Reviewed Artifacts**:
  - Formal Lean 4 + Mathlib module: `mathlib_project_rd2/MathlibEven/V4/CSLHyperreflexivity.lean` (`4,489` lines, `47` public + `9` private proved `theorem`/`lemma` declarations, `38` defs/structures/abbrevs/inductives with `0` dead defs; native `Subalgebra`, `Matrix`, `PartialOrder`, `OrderDual`, `geometric_hahn_banach_point_closed`, `IsAntichain.sperner`)
  - Exhaustive axiom audit harness: `mathlib_project_rd2/VerifyV4_47_2.lean` (`79` lines, `47 / 47` public theorem/lemma declarations audited via `#print axioms`)
  - Deep dive report: `mathlib_project_rd2/deep_dives_v4/deep_dive_v4_47_2_csl_hyperreflexivity.md` (`151` lines; re-verified after patching Davidson & Power `1984` $\to$ `1985` on L67, L106, L151)
- **Governing Standard**: `project-summary/04_originality_and_review_standard_v4.md` (Lean `v4.37.0-rc1` + native Mathlib4, isolated clean `/tmp` build, 100% `#print axioms` audit, strict live 3-dimensional originality verification)
- **Review Date**: `2026-12-01`
- **Final Stage-3 Verdict**: **PASS — Tier 1 Verified Flagship Original** *(Re-verified after `CONDITIONAL PASS` 1-year Davidson & Power bibliography patch)*

---

## 1. Executive Summary of Verdict

Case `47-2` (`R26`) — the final Even-Track case of the v4.0 campaign — passes **Gate 1 (`10 / 10` mandatory checklist items complete, with all 5 mandatory prior-art cuts cleanly retained and the `Davidson & Power 1984 → 1985` bibliography year typo patched and independently re-verified)**, **Gate 2 (isolated clean `/tmp` build of `4,794` jobs in `12.8s` with `0` errors and `0` warnings and `0` `maxHeartbeats` overrides; `47 / 47` public theorem/lemma declarations strictly $\subseteq$ `[propext, Classical.choice, Quot.sound]` with `transpose_mem_cslAlg_orderDual` using only `[Quot.sound]` and zero `Lean.ofReduceBool`; `0` forbidden tokens, `0` dead definitions, `0` CJK characters, `0` local home-directory path leaks; `26 / 26` verified exact line anchors; and independent Python verification of $A_n$ for $2 \le n \le 20$ and both primal/dual certificates for the sharp one-endpoint boundary $V \times A_3 = 9/2 < 5$)**, and the **Strict Live 3-Dimensional Originality Audit**.

While explicitly crediting Watts (2006, *EJC* **13** #R74) for the standalone graph invariant $bc^*(G)$, Gregory–Pullman (1983) & Fiorini et al. (2012/2015) for standalone half-graph and crown-graph values, Arveson (1974/1975) / Davidson–Power (1985/1986) / Kraus–Larson (1986) for $\ell^2 \to \ell^2$ nest/CSL hyperreflexivity, Brightwell–Scheinerman (1992) for $\dim^*(P)$, and Oikhberg (2009) for $\Pi_2$-hyperreflexivity, this work establishes **five genuinely uncovered, tightly integrated operator-algebraic and structural-calculus theorems**:
1. **Operator-norm bifurcation & unconditional Hahn–Banach minimax duality (`M1`–`M2`)**: $\kappa_{\infty\to\infty}(P) = \kappa_{1\to 1}(P) = 1$ universally, while $\kappa_{\mathrm{HS}}(\mathcal{A}(P))^2 = \kappa_{\ell^1}(\mathcal{A}(P)) = \dim_2^*(P) = bc^*(H(P))$ with zero-solver Hahn–Banach strong LP duality (`geometric_hahn_banach_point_closed`), exact biclique-to-order-ideal collapse, and exact extremal-operator attainment $T^*_{ij} = \sqrt{W^*_{ij}}$;
2. **Nest–Diagonal norm inversion (`M3`–`M4`)**: reversing Arveson's $\ell^2 \to \ell^2$ hierarchy ($\kappa_{\mathrm{HS}}(\mathcal{T}_n)^2 = n - 1 \to \infty$ vs. $\kappa_{\mathrm{HS}}(\mathcal{D}_n)^2 = 4 - 2/\lceil n/2 \rceil < 4$);
3. **Exact ordinal-sum calculus & all block upper-triangular CSL algebras (`M6`)**: $\dim_2^*(P \oplus Q) = \dim_2^*(P) + \dim_2^*(Q) + \mathbf{1}[\top_P \wedge \bot_Q]$ and closed form for every $\mathcal{T}(n_1, \dots, n_r)$;
4. **Co-normal Kronecker tensor-product calculus (`M7`, `M9`)**: universal subadditivity for the disjunctive/co-normal bipartite product $H(P \times Q)$ (distinct from Watts' weak product), exact dual-endpoint additivity, and the sharp one-endpoint boundary $\dim_2^*(V \times A_3) = 9/2 < 5$;
5. **Adjoint self-duality, $C_2$ rigidity, $B_k$ / $S_k$ / $S_2$ jump, and Sperner's unbounded integrality gap (`M5`, `M8`, `M9`)**: $\mathcal{A}(P)^* = \mathcal{A}(P^{\mathrm{op}})$, $\dim_2^*(P) = 1 \iff P \simeq_o C_2$, $\dim_2^*(S_2) = 3 > 2$, and unbounded multiplicative separation between $\dim_2(A_n)$ and $\dim_2^*(A_n)$ via Mathlib's `IsAntichain.sperner`.

Accordingly, `R26 (47-2)` is **ACCEPTED** as a **Tier 1 Verified Flagship Original**, completing the entire Even Track (`11 / 11` cleared Even-Track cases accepted!).

---

## 2. Gate 1 — Item-by-Item Completion Audit (`M1`–`M10`)

Every mandatory item from the Stage-1 clearance packet (`M1`–`M10`) was audited directly against `CSLHyperreflexivity.lean`, `VerifyV4_47_2.lean`, and `deep_dive_v4_47_2_csl_hyperreflexivity.md`:

| ID | Stage-1 Mandatory Requirement | Audited Lean Declaration(s) & Exact Lines | Deep Dive Section | Status |
| :--- | :--- | :--- | :--- | :---: |
| **`M1`** | CSL subalgebra reflexivity (`mem_cslSubalgebra_iff_invariant_ideals`) + universal `cslProj` optimality across all 4 norms + exact $\kappa_{\infty\to\infty}(P) = \kappa_{1\to 1}(P) = 1$ | `mem_cslAlg_iff_invariant_ideals` (`L164`), `mem_cslSubalgebra_iff_invariant_ideals` (`L192`), `distToCSL_min_all_norms` (`L293`), `csl_linf_l1_arveson_exact` (`L339–L426`) | §1, §3 | **Complete** |
| **`M2`** | Weak duality, exact biclique-to-order-ideal collapse (`dim2Star_eq_fractionalBicliqueCover`), Hahn–Banach Farkas alternative (`geometric_hahn_banach_point_closed`), unconditional strong LP minimax duality & extremal-operator attainment $T^*_{ij} = \sqrt{W^*_{ij}}$ | `hs_l1_hyperreflexivity_weak_duality` (`L516`), `dim2Star_eq_fractionalBicliqueCover` (`L600`), `farkas_primal_or_dual` (`L767`), `csl_hs_l1_strong_minimax_duality` (`L1051–L1404`), `dim2Star_congr` (`L1468`) | §1, §3, §5.1 | **Complete** |
| **`M3`** | Chains / Nest algebras $\mathcal{T}_n$: $\kappa_{\mathrm{HS}}^2 = \kappa_{\ell^1} = n - 1$ | `csl_chain_hs_exact` (`L1482–L1618`) | §1, §3 | **Complete** |
| **`M4`** | Antichains / Diagonal algebras $\mathcal{D}_n$: $4 - 2/\lceil n/2 \rceil < 4$ (Nest–Diagonal norm inversion) | `csl_antichain_hs_exact` (`L1643–L1887`) | §1, §3 | **Complete** |
| **`M5`** | Boolean cubes $B_k$ ($= k$), Dushnik–Miller $S_k$ ($k \ge 3$: $= k$), and sharp $S_2$ jump ($3 > 2$) | `csl_boolean_cube_hs_exact` (`L1902`), `csl_standard_example_hs_exact` (`L2093`), `csl_standard_example_two_jump` (`L2253–L2433`) | §1, §3 | **Complete** |
| **`M6`** | Exact ordinal-sum law $\dim_2^*(P \oplus Q) = \dim_2^*(P) + \dim_2^*(Q) + \mathbf{1}[\top_P \wedge \bot_Q]$ & closed form for all block upper-triangular algebras $\mathcal{T}(n_1, \dots, n_r)$ | `csl_ordinal_sum_exact` (`L2520–L3002`), `block_upper_triangular_hs_exact` (`L3118–L3159`) | §1, §3 | **Complete** |
| **`M7`** | Kronecker tensor-product subadditivity for co-normal $H(P \times Q)$ & dual-endpoint exact additivity | `kroneckerProd_mem_cslAlg` (`L3175`), `csl_tensor_product_subadditivity_and_endpoint_equality` (`L3201–L3582`) | §1, §3 | **Complete** |
| **`M8`** | Adjoint transposition $\mathcal{A}(P)^* = \mathcal{A}(P^{\mathrm{op}})$, self-duality, $|P| \ge 3 \implies \dim_2^*(P) \ge 2$, and $C_2$ rigidity | `transpose_mem_cslAlg_orderDual` (`L3592`), `csl_adjoint_duality` (`L3708`), `two_le_dim2Star_of_three_le_card` (`L3721`), `csl_hs_c2_rigidity` (`L3845–L3926`) | §1, §3 | **Complete** |
| **`M9`** | Strict tensor subadditivity ($A_2 \times A_2 = 3$, $A_2 \times A_3 = 10/3$), sharp one-endpoint boundary ($V \times A_3 = 9/2 < 5$), and Sperner unbounded integrality gap via `IsAntichain.sperner` | `csl_tensor_strict_antichain_boundaries` (`L3963`), `csl_tensor_strict_vee_a3` (`L3995–L4396`), `sperner_int2Dim_antichain` (`L4408`), `csl_sperner_integrality_gap_exact_and_unbounded` (`L4443–L4483`) | §1, §3, §5.2 | **Complete** |
| **`M10`** | Clean build (`0` errors/warnings), expanded `#print axioms` on all `47/47` public declarations, `0` hygiene defects, all 5 strict prior-art cuts + Davidson & Power (`1985`) citation verified | `VerifyV4_47_2.lean` (`L1–L79`), `deep_dive_v4_47_2_csl_hyperreflexivity.md` (`L1–L151`, re-verified `1984` count = `0`, `1985` count = `3`) | §2, §4, §6, §7, §8 | **Complete** |

**Gate 1 Verdict**: **PASS (`10 / 10` Complete)**.

---

## 3. Gate 2 — Mathematical, Build, Axiom, Hygiene & Independent Computational Audit

### 3.1 Isolated Clean Build & Exhaustive `#print axioms` Verification
Executed in a fresh isolated `/tmp` directory copying `mathlib_project_rd2` excluding `.lake/` and `.git/`, symlinking `.lake/packages` read-only, and running Lean `v4.37.0-rc1`:
- **Isolated Module Build**: `lake build MathlibEven.V4.CSLHyperreflexivity`
  - **Exit Code**: `0` (`12.8s`, `4,794` jobs)
  - **Errors / Warnings**: **`0` errors, `0` warnings** (`0` `maxHeartbeats` overrides)
- **Standalone Axiom Audit**: `lake env lean VerifyV4_47_2.lean`
  - **Exit Code**: `0` (`4.3s`)
  - **Coverage**: **`47 / 47` public theorem and lemma declarations audited** (100% of public theorems & lemmas; all `9` `private` helpers transitively verified).
  - **Axiom Whitelist Compliance**: Every single declaration (`47 / 47`) depends strictly on a subset of `[propext, Classical.choice, Quot.sound]`, with `transpose_mem_cslAlg_orderDual` depending solely on `[Quot.sound]`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, and `0` custom axioms.

### 3.2 Static Hygiene, Line Anchors & Independent Python Audit
- **Static Hygiene**: `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom `axiom`, `0` `unsafe`, `0` `partial def`, `0` `maxHeartbeats`, `0` dead defs (`38 / 38` defs live), `0` CJK characters, `0` local home-directory path leaks.
- **Line Anchors**: All `26 / 26` audited line anchors in §3 of `deep_dive_v4_47_2_csl_hyperreflexivity.md` verified to exact declaration lines.
- **Independent Python Exact Verification**:
  - Verified $\frac{n(n-1)}{\lfloor n/2 \rfloor \lceil n/2 \rceil} = 4 - \frac{2}{\lceil n/2 \rceil}$ for all $2 \le n \le 20$ ($A_4 = 3$, $A_6 = A_2 \times A_3 = 10/3$, $A_7 = 7/2$).
  - Independently constructed the 9-element poset $V \times A_3$, verified that all `9` primal ideals in §5.2 are proper lower sets and separate every forbidden pair at least twice (primal value $= 9/2$), and exhaustively evaluated the dual cut count $\big(\sum_a (1 - z_a)\big)\big(\sum_a n_a\big) + \sum_a n_a(2 - n_a)$ across all $4^3 = 64$ valid slice states, confirming exact maximum $= 4$ (dual value $= 18/4 = 9/2$).
- **Bibliography Patch Re-Verification**: Live citation check initially caught `Davidson & Power (1984)` for *J. London Math. Soc.* (2) **32**(1), 157–165 (actually published in **1985**); R&D #2 patched all 3 occurrences (L67, L106, L151), independently re-verified (`1984` count = `0`, `1985` count = `3`).

**Gate 2 Verdict**: **PASS (100% Clean)**.

---

## 4. Live 3-Dimensional Originality Audit

### 4.1 Search Scope & Verbatim Queries
Live web search queries executed across arXiv, *Electronic J. Combinatorics*, *J. London Math. Soc.*, *Math. Scand.*, *Annals of Math.*, *Order*, Mathlib4, and general academic web (`2026-12-01`):
1. `"hyperreflexivity" "Hilbert-Schmidt" OR "Frobenius" "CSL algebra" OR "nest algebra" "fractional biclique" OR "ordinal sum"`
2. `"Oikhberg" 2009 "hyperreflexivity" OR "Pi_2" OR "operator space" AND "Watts" 2006 "R74" "biclique"`
3. `"Davidson" "Power" "Failure of the distance formula" "Journal of the London Mathematical Society" "32" "157"`
4. `"fractional biclique cover" "ordinal sum" OR "Boolean" OR "standard example" OR "co-normal" OR "disjunctive" OR "poset"`

### 4.2 Closest Matches (Sorted by Relevance)

1. **V. L. Watts (2001 / 2006)** — *Fractional biclique covers and partitions of graphs* (*Electron. J. Combin.* **13**, #R74, 2006)
   - **URL**: `https://doi.org/10.37236/1100`
   - **Overlap**: General graph invariant $bc^*(G)$ and LP duality (explicitly credited in §4.1; our `dim2Star_eq_fractionalBicliqueCover` identifies $\dim_2^*(P) = bc^*(H(P))$).
   - **Substantive Difference**: Watts studies weak (tensor) graph products rather than the co-normal/disjunctive bipartite product $H(P \times Q)$ (`M7`, `M9`), does not prove the poset biclique-to-order-ideal collapse (`M2`), ordinal-sum law (`M6`), or any operator-algebraic CSL hyperreflexivity theorems (`M1`–`M4`, `M8`).

2. **D. A. Gregory & N. J. Pullman (1983) & S. Fiorini, S. Massar, S. Pokutta, H. R. Tiwary, & R. de Wolf (STOC 2012; *J. ACM* 62(2), 2015)**
   - **Overlap**: Standalone combinatorial values for half-graphs ($n - 1$) and crown graphs ($4 - 2/\lceil n/2 \rceil$) (explicitly credited in §4.2).
   - **Substantive Difference**: Neither paper establishes the CSL Hilbert–Schmidt / $\ell^1$ hyperreflexivity identification or the Nest–Diagonal norm inversion reversing Arveson's $\ell^2 \to \ell^2$ hierarchy (`M1`–`M4`).

3. **W. B. Arveson (1974, 1975), K. R. Davidson & S. C. Power (1985, 1986), J. Kraus & D. R. Larson (1986), & T. Oikhberg (2009)**
   - **URL**: `https://doi.org/10.1112/jlms/s2-32.1.157` / `https://doi.org/10.7146/math.scand.a-15108`
   - **Overlap**: Classical $\ell^2 \to \ell^2$ hyperreflexivity of nest/CSL algebras and $\Pi_2$-hyperreflexivity of operator spaces (all explicitly credited and distinguished in §4.3 & §4.5).
   - **Substantive Difference**: None of these works establish the exact HS / $\ell^1$ hyperreflexivity LP minimax identity, Nest–Diagonal inversion, ordinal-sum calculus, or co-normal tensor-product bounds for finite CSL algebras.

4. **G. Brightwell & E. R. Scheinerman (1992)** — *Fractional dimension of partial orders* (*Order* **9**(2), 139–158)
   - **Overlap**: Adjacent fractional poset invariant $\dim^*(P)$ (explicitly contrasted in §4.4: $\dim^*(C_n) = 1$ vs. $\dim_2^*(C_n) = n - 1$).

5. **Mathlib4 (`leanprover-community/mathlib4`)**
   - **Overlap**: Native `Subalgebra`, `Matrix`, `PartialOrder`, `OrderDual`, `geometric_hahn_banach_point_closed`, `IsAntichain.sperner` — all cleanly integrated.
   - **Substantive Difference**: No overlap found within the scope of this search in Mathlib4 for CSL/nest algebras, Arveson hyperreflexivity constants, or fractional biclique covers.

### 4.3 Three-Dimensional Originality Verdict
- **Dimension A (Statement Originality)**: **High (Uncovered)** — No overlap found within the scope of this search for the unified HS/$\ell^1$ CSL hyperreflexivity theory (`M1`–`M4`), exact ordinal-sum & block upper-triangular calculus (`M6`), co-normal Kronecker tensor-product subadditivity / dual-endpoint additivity / $V \times A_3 = 9/2$ boundary (`M7`, `M9`), or Sperner's unbounded integrality gap for CSL hyperreflexivity (`M9`).
- **Dimension B (Proof Originality)**: **High** — Zero-solver finite-dimensional Farkas/minimax duality from Mathlib's `geometric_hahn_banach_point_closed` (`M2`), lossless biclique-to-ideal collapse (`M2`), exact primal/dual ordinal-sum and tensor-product liftings (`M6`–`M7`), and direct `IsAntichain.sperner` integrality separation (`M9`).
- **Dimension C (Formalization Originality)**: **High** — First Mathlib4 formalization (`v4.37.0-rc1`) of finite CSL operator algebras and Arveson hyperreflexivity constants across four matrix norms (`4,489` lines, `47/47` audited public theorems/lemmas, `12.8s` build, zero `sorry` or `native_decide`).
- **Honest Tier Assignment**: **Tier 1 Verified Flagship Original**.

---

## 5. Post-Acceptance Evaluation (Dimensions 3, 4, 5)

- **Dimension 3 (Mathematical Depth & Generality)**: **9.6 / 10** — General finite-poset operator-algebraic duality over $\mathbb{R}$, striking Nest–Diagonal norm inversion, complete ordinal-sum and block upper-triangular closed forms, sharp co-normal tensor-product boundary $V \times A_3 = 9/2 < 5$, and unbounded Sperner integrality gap with transparent open problems.
- **Dimension 4 (Formalization Engineering & Verification Hygiene)**: **9.8 / 10** — `4,489` lines building in `12.8s` with `0` errors/warnings and `0` `maxHeartbeats` overrides, `47 / 47` public declarations audited cleanly (`transpose_mem_cslAlg_orderDual` uses only `[Quot.sound]`), `0` dead defs, and clean use of `geometric_hahn_banach_point_closed` and `IsAntichain.sperner`.
- **Dimension 5 (Exposition, Prior-Art Honesty & Accessibility)**: **9.7 / 10** — Exemplary 100% English deep dive with beginner-friendly glossary, `26 / 26` exact line anchors, all 5 strict prior-art cuts explicitly articulated, and zero remaining bibliographic errors after the Davidson & Power (`1985`) fix.
