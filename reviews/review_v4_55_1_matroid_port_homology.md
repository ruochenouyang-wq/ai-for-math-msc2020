# Independent Stage-3 Review (v4.0): Case `R21 (55-1)` — Hereditary $\mathbb{F}_2$-Simplicial Homology Characterization of Matroid-Port Access Structures

- **Case ID**: `R21 (55-1)` — `MatroidPortHomology.lean`
- **Track & R&D Window**: Odd Track — R&D Window #1 (`mathlib_project/`)
- **MSC2020 Cross-Domain Route**: `55U10` / `55U15` (Abstract simplicial complexes & chain complexes) $\longrightarrow$ `05B35` (Matroids) / `94A62` (Secret sharing & access structures)
- **Reviewed Artifacts**:
  - `mathlib_project/MathlibProject/V4/MatroidPortHomology.lean` (`7,693` lines, `359` live declarations: `140` definitions/structures/abbreviations/inductives + `219` theorems/lemmas)
  - `mathlib_project/VerifyV4_55_1.lean` (`44` lines, `35/35` exported theorems & bridges audited via `#print axioms`)
  - `mathlib_project/deep_dives_v4/deep_dive_v4_55_1_matroid_port_homology.md` (`200` lines, 100% English, byte-identical to `workspace/deep_dives/deep_dive_55_1_matroid_port_homology.md`)
- **Stage-3 Verdict**: **PASS — Tier 2 Verified Scoped Original**

---

## 1. Executive Decision Summary

Case `R21 (55-1)` passes all v4.0 Stage-3 acceptance gates cleanly on first submission and is graded **Tier 2 Verified Scoped Original**, matching its cleared Stage-1 positioning with complete bibliographic and mathematical honesty:

1. **Honest Forward-Theorem Attribution (`Swartz 2003` & `Chari 1993`)**: The deep dive explicitly credits **E. Swartz (2003)** (*"Topological representations of matroids"*, *J. Amer. Math. Soc.* **16**(2), 427–442, Theorem 3.1) and **M. K. Chari (1993)** (*"Steiner complexes, matroid ports, and shellability"*, *J. Combin. Theory Ser. B* **59**(1), 41–68) for establishing the stronger forward homotopy equivalence $\mathcal{S}(M, p) \simeq \bigvee_{i=1}^{\beta(M)} S^{r(M)-2}$ and non-pure shellability / combinatorial Alexander duality. Theorem 5 (`matroid_port_homology_concentration_and_crapo_beta_theorem`) is transparently framed as an elementary, self-contained Mayer–Vietoris cone-splitting reproof of the $\mathbb{F}_2$-homological corollary via Tutte's (1966) connectivity lemma and Crapo's (1967) $\beta$-recurrence.
2. **Genuine Scoped Original Contributions**:
   - Formulating the converse hereditary homological recognition program `(H1) + (H2) + (H3)` across minors (`SatisfiesH123Hereditary`, `#L4310`);
   - Proving unconditional homological refutations of all four Seymour (1976) excluded-minor classes, including a purely algebraic proof for the entire infinite family $\Psi_s$ ($\forall s \ge 3$, `#L4917`);
   - Proving an unconditional exhaustive Dedekind-4 equivalence across all `168` monotone Boolean functions (`114` connected, `20` $S_4$-orbits = `16` matroid-port orbits vs. `4` forbidden-minor orbits) alongside an honest conditional global equivalence parameterized by the explicit `Prop` hypothesis `SeymourForbiddenMinorProp` (`#L5852`, `#L5866`);
   - Machine-verifying the universal sparse-paving Crapo $\beta$-formula $\binom{m-2}{r-1} - |\mathcal{N}|$ (`#L6388`), strict non-purity of $M(K_4)$, Fano / Alexander-dual $Q_6$ / Non-Fano homology, the abstract `ModularRankSpace` Ingleton inequality violated by Vámos $V_8$ (`16 > 15`), hereditary necessity ($C_5$), strict 3-way independence of `(H1),(H2),(H3)`, and 6-vertex $\mathbb{R}P^2$ $\mathbb{F}_2$ 2-torsion splitting;
   - Building full bidirectional native Mathlib4 bridges (`Section 11`, `#L6912–#L7691`) connecting `FinMatroid m` $\leftrightarrow$ `Matroid (Fin m)` (preserving `eRk`, `eRank`, `Matroid.dual`, `Matroid.delete`, `Matroid.contract`) and the $\mathbb{F}_2$ chain complex $\leftrightarrow$ `ZMod 2` `LinearMap` / `Submodule` / `Module.finrank`.

---

## 2. Gate 1 — Item-by-Item Pre-Coding Checklist Audit (`M1–M10` + Mathlib4 Section 11)

All `10/10` checklist items plus native Mathlib4 integration are **Complete**, with `88/88` paired declaration-and-line anchors in `deep_dive_v4_55_1_matroid_port_homology.md` verified exact (`0` mismatches):

| Item | Requirement | Lean 4 Declarations & Verified Anchors | Deep Dive Section | Status |
| :---: | :--- | :--- | :---: | :---: |
| **M1** | $\mathbb{F}_2$ chain complex ($\partial^2 = 0$, rank–nullity, sound certified RREF solver `checkRREF`) + native `ZMod 2` `LinearMap`/`Submodule`/`Module.finrank` bridge | `f2_chain_complex_boundary_sq_zero_and_homology_engine` (`#L2078`), `checkRREF` (`#L1019`), `bdryLinearMap_comp_self` (`#L7181`), `dimF2_eq_finrank_submodule` (`#L7116`), `redBetti_eq_finrank_sub` (`#L7191`) | §4.1, §5, §6.5 | **Complete** |
| **M2** | Cone contraction homotopy (`cone_acyclic`) and exact hollow simplex homology $\mathrm{redBetti}(\partial\Delta^{s-1}, d) = \delta_{d, s-1}$ ($\forall s \ge 2$) | `coneOp` (`#L2101`), `cone_acyclic` (`#L2147`), `hollowSimplex` (`#L2170`), `cone_acyclicity_and_hollow_simplex_homology` (`#L2185`) | §5, §6.1 | **Complete** |
| **M3** | Exact $d = 0$ criterion and Mayer–Vietoris cone-splitting exact sequence for `delC` and `linkC` | `delC` (`#L2298`), `linkC` (`#L2309`), `mayer_vietoris_cone_splitting_exact_sequence` (`#L2427`) | §5, §6.1 | **Complete** |
| **M4** | Relabeling invariance and all 6 minor/Alexander-duality functorial identities + bidirectional Mathlib4 `Matroid (Fin m)` bridge | `access_structure_minor_functoriality_and_alexander_duality` (`#L3587`), `FinMatroid.toMatroid` (`#L7264`), `matroidToFinMatroid` (`#L7410`), `FinMatroid.toMatroid_dualM` (`#L7474`), `FinMatroid.toMatroid_delM` (`#L7515`), `FinMatroid.toMatroid_conM` (`#L7608`) | §5, §6.5 | **Complete** |
| **M5** | Elementary Mayer–Vietoris reproof of Swartz (2003, Thm 3.1) / Chari (1993) $\mathbb{F}_2$-corollary: Tutte connectivity, $\beta(M)$ recurrence & positivity, exact concentration, hereditary `(H1)+(H2)+(H3)` | `tutte_del_or_con_connected` (`#L4033`), `crapoBetaZ_del_con` (`#L3887`), `crapoBetaZ_nonneg_and_pos` (`#L4238`), `matroid_port_redBetti_exact` (`#L4334`), `matroid_port_homology_concentration_and_crapo_beta_theorem` (`#L4736`), `mathlib_matroid_port_homology_theorem` (`#L7646`) | §2, §5, §6.1, §6.5 | **Complete** |
| **M6** | Unconditional refutation of all 4 Seymour (1976) forbidden-minor classes ($\Phi = P_4$, infinite family $\Psi_s$ for all $s \ge 3$, $C_\Phi$, $C_\Phi^*$) | `asPhi` (`#L4871`), `asPsi` (`#L4876`), `asCPhi` (`#L4891`), `asCPhiDual` (`#L4895`), `seymour_four_forbidden_minor_refutations` (`#L4917`) | §5, §6.2 | **Complete** |
| **M7** | Unconditional exhaustive Dedekind-4 IFF (`168` monotone / `114` connected / `20` $S_4$-orbits) + honest conditional global IFF under explicit `Prop` `SeymourForbiddenMinorProp` | `matroidTables4` (`#L5564`), `SeymourForbiddenMinorProp` (`#L5852`), `exhaustive_n4_iff_and_conditional_seymour_equivalence` (`#L5866`) | §2, §5, §6.3 | **Complete** |
| **M8** | General Crapo $\beta$-duality, uniform & sparse-paving $\beta$-formulas, non-pure $M(K_4)$ witness, Fano $F_7$, Alexander dual $Q_6 = F_7^*$, Non-Fano $F_7^-$ | `crapoBetaZ_dualM` (`#L5988`), `crapoBetaZ_uniformMatroid` (`#L6138`), `crapoBetaZ_sparsePaving` (`#L6388`), `matroidK4` (`#L6549`), `matroidF7` (`#L6557`), `matroidF7m` (`#L6565`), `nonpure_matroid_ports_and_fano_alexander_duality` (`#L6582`) | §5, §6.4 | **Complete** |
| **M9** | Vámos $V_8$ (`redBetti 3 = 15`, hereditary `(H1)+(H2)+(H3)`) + universal `ModularRankSpace` Ingleton inequality violated by $V_8$ (`16 > 15`) | `matroidV8` (`#L6650`), `ModularRankSpace` (`#L6656`), `modularRankSpace_ingleton` (`#L6674`), `IsModularRep` (`#L6711`), `vamos_v8_non_ideal_boundary` (`#L6722`) | §5, §6.4 | **Complete** |
| **M10** | Hereditary necessity ($C_5$ top-level `(H1)+(H2)+(H3)` yet `delAS asC5 4 = asPhi`), strict 3-way independence of `(H1),(H2),(H3)`, and 6-vertex $\mathbb{R}P^2$ 2-torsion splitting | `asC5` (`#L6757`), `rp2Complex` (`#L6774`), `sharp_axiom_independence_hereditary_c5_and_rp2_torsion_splitting` (`#L6788`) | §5, §6.4 | **Complete** |

---

## 3. Gate 2 — Mathematical, Computational, Build & Bibliographic Audit

### 3.1 Isolated Clean Build & Axiom Verification
An isolated fresh build directory was created under `/tmp` with a clean `.lake` (linking only `.lake/packages`), compiling `MathlibProject.V4.MatroidPortHomology` from scratch and executing `lake env lean VerifyV4_55_1.lean`:

- **Isolated Clean Build**: **`BUILD_EXIT=0`** in **`23.67s`** (`4,098` jobs, **`0` errors**, **`0` warnings**, **`0` `maxHeartbeats`**).
- **Standalone Axiom Audit (`VerifyV4_55_1.lean`)**: **`VERIFY_EXIT=0`** in **`3.94s`** — **`35 / 35`** audited declarations (all 10 main theorems, 9 supporting combinatorial/homological theorems, and 15 Section 11 Mathlib4 bridge theorems + `mathlib_matroid_port_homology_theorem`) depend strictly on **`[propext, Classical.choice, Quot.sound]`** (`0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` custom axioms).

### 3.2 Static Hygiene & Workspace Sync Audit
- **`MatroidPortHomology.lean`** (`7,693` lines, `453,389` bytes): `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom `axiom`, `0` `unsafe`, `0` `partial `, `0` `implemented_by`, `0` `@[extern`, `0` `maxHeartbeats`, `0` `maxRecDepth`, `0` dead defs across all `140` definitions/structures/abbreviations/inductives, `0` CJK characters, `0` local home-directory path leaks.
- **`VerifyV4_55_1.lean`** (`44` lines): `0` forbidden tokens, `0` CJK, `0` local home-directory path leaks.
- **Deep Dive & Standing Rule #4 Mirror**: `deep_dive_v4_55_1_matroid_port_homology.md` (`200` lines, `33,004` bytes) is byte-identical (`True`) to `workspace/deep_dives/deep_dive_55_1_matroid_port_homology.md`, with `0` CJK, `0` local home-directory path leaks, and `88 / 88` paired `#L` anchors exact (`0` mismatches).

### 3.3 Definitions, Quantifiers & Independent Python Verification
Direct inspection of `IsConnAS` (`#L4282`), `SatisfiesH1`/`H2`/`H3`/`SatisfiesH123Hereditary` (`#L4287–#L4312`), `matroid_port_redBetti_exact` (`#L4334`), `seymour_four_forbidden_minor_refutations` (`#L4917`), `SeymourForbiddenMinorProp` (`#L5852`), `exhaustive_n4_iff_and_conditional_seymour_equivalence` (`#L5866`), `ModularRankSpace` / `modularRankSpace_ingleton` (`#L6656–#L6707`), `vamos_v8_non_ideal_boundary` (`#L6722`), `sharp_axiom_independence_hereditary_c5_and_rp2_torsion_splitting` (`#L6788`), and `mathlib_matroid_port_homology_theorem` (`#L7646`) confirms non-vacuous quantifiers, exact cardinality grading ($d = |\sigma|$, so `redBetti Δ d = dim \tilde{H}_{d-1}(Δ; F_2)`), and genuine `Matroid (Fin m)` / `ZMod 2` Mathlib4 round-trip bridges.

Independent Python stdlib verification reproduced every combinatorial and homological invariant from scratch:
- **Sparse-paving Crapo $\beta$-invariants**: $\beta(M(K_4)) = \binom{4}{2}-4 = 2$, $\beta(F_7) = \binom{5}{2}-7 = 3$, $\beta(F_7^-) = \binom{5}{2}-6 = 4$, $\beta(V_8) = \binom{6}{3}-5 = 15$.
- **Vámos $V_8$ Ingleton violation**: on $A=\{0,1\}, B=\{2,3\}, C=\{4,5\}, D=\{6,7\}$, `LHS = 16 > 15 = RHS`.
- **Seymour forbidden minors & $C_5$ ($\mathbb{F}_2$ Gaussian-elimination homology)**:
  - $\Phi = P_4$: `redBetti = {0:0, 1:0, 2:0, 3:0, 4:0}` (fails `(H2)`);
  - $\Psi_3$: `redBetti = {1:1, 2:1}`; $\Psi_4$: `redBetti = {1:1, 3:1}` (fails `(H1)`);
  - $C_\Phi$: `redBetti = {2:1}`, at $e=3$: `del={1:1}, con={1:2}` $\implies$ `1 ≠ 0 + 2` (fails `(H3)`);
  - $C_\Phi^*$: `redBetti = {1:1}`, at $e=3$: `del={1:2}, con={1:1}` $\implies$ `1 ≠ 2 + 0` (fails `(H3)`);
  - $C_5$: `redBetti = {2:1}`, deleting vertex `4` yields `asPhi`.
- **6-vertex $\mathbb{R}P^2$ triangulation**: `redBetti = {0:0, 1:0, 2:1, 3:1, 4:0, 5:0, 6:0}` ($\tilde{\beta}_1 = \tilde{\beta}_2 = 1$).
- **Dedekind-4 enumeration**: `168` monotone access structures, `114` connected, `20` $S_4$-orbits.

### 3.4 Live Bibliographic Verification (`12 / 12` Citations Verified Verbatim)
Every single citation in `## 8. References` was live-verified via web search:
1. A. Björner (1992), *"The homology and shellability of matroids and geometric lattices"*, in *Matroid Applications*, Encyclopedia of Mathematics and Its Applications, vol. 40, Cambridge Univ. Press, pp. 226–283 — **Verified**.
2. A. Björner & M. L. Wachs (1996), *"Shellable nonpure complexes and posets. I"*, *Trans. Amer. Math. Soc.* **348**(4), 1299–1327 — **Verified**.
3. E. F. Brickell & D. M. Davenport (1991), *"On the classification of ideal secret sharing schemes"*, *J. Cryptology* **4**(2), 123–134 — **Verified**.
4. M. K. Chari (1993), *"Steiner complexes, matroid ports, and shellability"*, *J. Combin. Theory Ser. B* **59**(1), 41–68 — **Verified**.
5. H. H. Crapo (1967), *"A higher invariant for matroids"*, *J. Combin. Theory* **2**(4), 406–417 — **Verified**.
6. A. W. Ingleton (1971), *"Representation of matroids"*, in *Combinatorial Mathematics and Its Applications* (D. J. A. Welsh, ed.), Academic Press, pp. 149–167 — **Verified**.
7. A. Lehman (1964), *"A solution of the Shannon switching game"*, *J. Soc. Indust. Appl. Math.* **12**(4), 687–725 — **Verified**.
8. J. Martí-Farré & C. Padró (2010), *"On secret sharing schemes, matroids and polymatroids"*, *J. Math. Cryptol.* **4**(2), 95–120 — **Verified**.
9. P. D. Seymour (1976), *"A forbidden minor characterization of matroid ports"*, *Quart. J. Math. Oxford* **27**(4), 407–413 — **Verified**.
10. P. D. Seymour (1992), *"On secret-sharing matroids"*, *J. Combin. Theory Ser. B* **56**(1), 69–73 — **Verified**.
11. E. Swartz (2003), *"Topological representations of matroids"*, *J. Amer. Math. Soc.* **16**(2), 427–442 — **Verified**.
12. W. T. Tutte (1966), *"Connectivity in matroids"*, *Canad. J. Math.* **18**, 1301–1324 — **Verified**.

---

## 4. Live 3-Dimensional Originality Audit

### 4.1 Verbatim Search Queries & Scope
- **Scope**: Live web/scholarly search across topological combinatorics, matroid ports, secret-sharing access structures, and local Mathlib4 checkout (`mathlib_project/.lake/packages/mathlib/Mathlib/`).
- **Verbatim Queries**:
  1. `"Steiner complexes, matroid ports, and shellability" Chari 1993 "Journal of Combinatorial Theory"`
  2. `"A forbidden minor characterization of matroid ports" Seymour 1976 "Quarterly Journal" OR "On secret-sharing matroids" Seymour 1992`
  3. `"On secret sharing schemes, matroids and polymatroids" Marti-Farre Padro 2010 "Journal of Mathematical Cryptology"`
  4. `"matroid port" "reduced homology" OR "Betti" "Seymour" forbidden minor characterization access structure`
  5. `"Topological representations of matroids" Swartz 2003 "Journal of the American Mathematical Society"` (verified in Stage-1 / pre-release check)

### 4.2 Closest Prior Literature (Sorted by Relevance)
1. **E. Swartz (2003), *J. Amer. Math. Soc.* 16(2), 427–442 (Theorem 3.1) & M. K. Chari (1993), *JCTB* 59(1), 41–68**: Already prove the stronger forward homotopy equivalence $\mathcal{S}(M, p) \simeq \bigvee^{\beta(M)} S^{r(M)-2}$ and non-pure shellability / combinatorial Alexander duality for matroid ports. This directly bounds the forward concentration theorem to a reproof of a known corollary — preventing Tier 1 classification and justifying **Tier 2 Verified Scoped Original**.
2. **P. D. Seymour (1976), *QJM* 27(4), 407–413**: Proves the excluded-minor characterization of matroid ports ($\Phi, \Psi_s, C_\Phi, C_\Phi^*$). Here transparently carried as an explicit `Prop` hypothesis `SeymourForbiddenMinorProp` for the global converse while proved unconditionally at $n = 4$ and paired with original homological refutations of all four classes.
3. **E. F. Brickell & D. M. Davenport (1991), P. D. Seymour (1992), J. Martí-Farré & C. Padró (2010), A. W. Ingleton (1971)**: Establish the ideal secret-sharing / matroid-port / Vámos / Ingleton framework; none formulate the hereditary `(H1)+(H2)+(H3)` homological converse recognition characterization.

### 4.3 Three-Dimensional Originality Verdict
- **Statement Originality (Tier 2 — Scoped Original)**: Forward homology concentration is a known corollary of Swartz (2003, Thm 3.1) & Chari (1993), explicitly credited. The converse hereditary `(H1)+(H2)+(H3)` homological recognition characterization, the infinite-family $\Psi_s$ homological refutation, the unconditional Dedekind-4 equivalence, and the sharp boundary suite ($C_5$, 3-way independence, $\mathbb{R}P^2$ torsion, $M(K_4)$ non-purity, abstract `ModularRankSpace` Ingleton vs. $V_8$) constitute a genuine scoped cross-domain contribution.
- **Proof Originality (Tier 2 — Scoped Original)**: Elementary finite $\mathbb{F}_2$ Mayer–Vietoris cone-splitting reproof of forward concentration requiring neither shellability nor sphere arrangements; purely algebraic proof for all $\Psi_s$ ($s \ge 3$); certified sound RREF & Dedekind-4 branch-and-bound decision procedures without external reflection.
- **Formalization Originality (High — First in Lean 4 / Mathlib4)**: Zero prior Mathlib4 formalization of finite simplicial $\mathbb{F}_2$ reduced homology with Mayer–Vietoris cone-splitting, Crapo's $\beta$-invariant, Tutte's connectivity lemma, Seymour's forbidden minors, Ingleton's inequality, Vámos $V_8$, or secret-sharing access structures — fully bridged bidirectionally to native `Mathlib.Combinatorics.Matroid` and `ZMod 2` `Module.finrank`.

---

## 5. Post-Acceptance Evaluation (Dimensions 3, 4, 5)

- **Dimension 3 — Mathematical Significance & Cross-Domain Depth (`4.5 / 5`)**: Cleanly unites simplicial homology (`55U10`), structural matroid theory (`05B35`), and secret-sharing cryptography (`94A62`) with sharp negative boundaries ($C_5$, $\mathbb{R}P^2$, $M(K_4)$, Vámos $V_8$) and transparent honest scoping around Swartz (2003) and Seymour (1976).
- **Dimension 4 — Formalization Engineering & Mathlib Integration (`5.0 / 5`)**: `7,693` LOC compiling cleanly in `23.67s` with `0` warnings, `0` dead defs, `0` reflection, and an exemplary bidirectional Section 11 bridge to `Matroid (Fin m)` (`eRk`, `eRank`, `dual`, `delete`, `contract`) and `ZMod 2` `Submodule` / `Module.finrank`.
- **Dimension 5 — Reproducibility, Hygiene & Exposition (`5.0 / 5`)**: `12/12` live-verified references, `88/88` exact `#L` line anchors, byte-identical Standing Rule #4 mirror, and clear grading conventions (`d = |\sigma|`).

---

## 6. Final Verdict

**PASS — Tier 2 Verified Scoped Original** (`R21 / 55-1` accepted on first pass; 3-way synced across `independent-reviews/v4/`, top-level `independent-reviews/`, and `independent-reviews/README.md`).
