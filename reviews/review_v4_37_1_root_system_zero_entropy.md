# Independent Peer-AI Stage-3 Verification & Originality Audit (v4.0) — R11 (Case `37-1`)

- **Case ID / Redo Slot**: `37-1` / `R11` (Odd Track, R&D Window #1)
- **Title**: Root-System Reflection Representations, Langlands Duality, and Combinatorial Zero-Entropy Rigidity in $\mathrm{GL}_r(\mathbb{Z})$ (`37E15 -> 20F55 / 15B36`)
- **Review Date**: 2026-12-01
- **Reviewed Deliverables**:
  - Lean source: `mathlib_project/MathlibProject/V4/RootSystemZeroEntropy.lean` (`2,844` lines)
  - Verification script: `mathlib_project/VerifyV4_37_1.lean` (`79` lines; `53` audited declarations)
  - Deep dive report: `mathlib_project/deep_dives_v4/deep_dive_v4_37_1_root_system_zero_entropy.md` (`206` lines)
- **Overall Verdict**: **PASS — Tier 1 Verified Flagship Original (ACCEPTED — CONFIRMED ORIGINAL)**

---

## 1. Gate 1 — Mandatory Items Checklist Verification (`M1–M10`)

Every pre-coding mandatory item (`M1–M10`) from the Stage-1 clearance packet is verified item-by-item against `RootSystemZeroEntropy.lean` and `deep_dive_v4_37_1_root_system_zero_entropy.md`:

| Item | Requirement | Lean Declaration(s) & Exact Lines | Deep-Dive Section | Status |
| :--- | :--- | :--- | :--- | :--- |
| `M1` | Native Mathlib `Matrix (Fin m) (Fin m) ℤ`/`ℕ` & `Equiv.Perm (Fin (m+1))`: anti-homomorphism $R_{\sigma \circ \pi} = R_\pi R_\sigma$, inverse identity, sign factorization $R_\pi = \Sigma_\pi M_\pi$, and $M_\pi = |R_\pi|$ | `anRepMatrix` (`L84`), `connectTheDotsMatrix` (`L90`), `descentSign` (`L97`), `sum_halfOpen_telescope` (`L156`), `connect_the_dots_equals_abs_an_rep` (`L243`) | §3.1 | **Complete** |
| `M2` | Entrywise submultiplicativity $|AB| \le |A||B|$, $|A^k| \le |A|^k$, general `PairwiseSignCoherent` iff, Weyl `HasRowSigns` equality iff, and exact $A_m$ specialization | `PairwiseSignCoherent` (`L278`), `sum_natAbs_eq_iff_signCoherent` (`L293`), `entrywise_submultiplicativity_and_equality_char` (`L379`) | §3.2 | **Complete** |
| `M3` | Arbitrary-rank Langlands-dual all-power trace isospectrality $\operatorname{tr}(|R_{C^T}(w)|^k) = \operatorname{tr}(|R_C(w)|^k)$ and zero-entropy duality under $D C = C^T D$ ($d_i > 0$) | `simpleReflMat` (`L970`), `weylWordMat` (`L975`), `weylWordMat_inv` (`L1016`), `langlands_dual_isospectrality` (`L1042`) | §3.4 | **Complete** |
| `M4` | Crown theorem on $\mathrm{GL}_r(\mathbb{Z})$: `CombZeroEntropy |R| ↔ IsBlockUpperSignedPerm R ↔ CombZeroEntropy |S|` via condensation DAG & top-layer peeling | `SupportReach` (`L518`), `SameSCC` (`L523`), `CombZeroEntropy` (`L529`), `peel_signed_perm_levels` (`L550`), `blockUpperSignedPerm_inv` (`L745`), `gl_r_z_zero_entropy_rigidity` (`L818`) | §3.3 | **Complete** |
| `M5` | Explicit sorting permutation `perm : Equiv.Perm (Fin r)` conjugating $R$ into block-upper-triangular normal form, plus $\forall k, i,\; (|R|^k)_{ii} \le 1$ and $\operatorname{tr}(|R|^k) \le r$ | `exists_sorting_perm` (`L1230`), `parabolic_permutation_normal_form_and_trace_bound` (`L1282`) | §3.5 | **Complete** |
| `M6` | $A_3 = S_4$ full 24-element census (`12/24` zero entropy, `0` inverse mismatches, `116/576` submult equalities), $(2,4,3,1)$ vs $(4,1,3,2)$ native `Matrix.charpoly` asymmetry, parabolic flag $(3,4,1,2)$, conjugacy non-invariance | `charpoly_fin_three_eq` (`L1391`), `isCombZeroEntropy3_iff` (`L1507`), `a3_s4_full_census_and_asymmetries` (`L1829`) | §4.1 | **Complete** |
| `M7` | $B_3 / C_3$ Langlands duality & 48-element census (`18/48` zero entropy, `0` inverse mismatches, `236/2304` equalities), Coxeter `[0,1,2]` ($X^3 - 2X^2 - 1$) vs inverse `[2,1,0]` ($X^3 - 2X^2 - 2X - 1$) via native `Matrix.charpoly` | `b3_c3_langlands_duality_and_census` (`L2106`) | §4.2 | **Complete** |
| `M8` | Rank-2 $B_2$ (`8`, `6/8`) & exceptional $G_2$ (`12`, `6/12`) censuses, `0` inverse mismatches, Coxeter `[1,0]` native `Matrix.charpoly` ($X^2 - 2X - 1$ & $X^2 - 3X - 1$) | `charpoly_fin_two_eq` (`L1379`), `g2_and_b2_exact_root_entropy_census` (`L2308`) | §4.3 | **Complete** |
| `M9` | (a) $\mathrm{GL}_2(\mathbb{Q})$ integrality boundary ($|R|^{k+1} = \frac{1}{2}J$ vs $|R^{-1}|^{k+1} = 2^k J$) & $\det = 2$ boundary directly on native `Matrix (Fin 2) (Fin 2) ℚ`; (b) pattern-containment non-closure $(3,4,1,2) \in \mathcal{Z}_4 \supset (2,3,1) \notin \mathcal{Z}_3$ vs universal 2-level normal form & $\operatorname{tr}(M^k) \le m$ for all $2^m$ layered permutations | `rational_and_nonunimodular_failure_boundaries` (`L2394`), `layeredPerm` (`L2601`), `layeredPerm_isBlockUpperSignedPerm` (`L2631`), `pattern_containment_nonclosure_and_layered_class` (`L2804`) | §5.1, §5.2 | **Complete** |
| `M10` | Clean `MathlibProject/V4/` build, `53/53` `#print axioms` strictly standard, zero dead defs / forbidden tokens / CJK / local path leaks / `route_37` / `v4.36`, legacy L76 formula typo fixed, Ringel (1994) cut, 100% English beginner-Lean deep dive & Originality Material Packet | `VerifyV4_37_1.lean` (`L1–L79`), `deep_dive_v4_37_1_root_system_zero_entropy.md` (`L1–L206`) | §1, §2, §6, §7 | **Complete** |

**Gate 1 Result**: **PASS (`10 / 10 Complete`, zero gaps).**

---

## 2. Gate 2 — Mathematical Correctness, Isolated Build, Axioms, Python & Hygiene Audit

### 2.1 Independent Isolated Clean Build & Axiom Verification
An independent isolated copy of `mathlib_project/` (excluding `.lake` and `.git`, symlinking `.lake/packages` read-only) was built from scratch in a clean temporary directory under `leanprover/lean4:v4.37.0-rc1`:
- **`lake build MathlibProject.V4.RootSystemZeroEntropy`**: `BUILD_EXIT=0` (`17.1s`, `3,658 jobs`, **0 errors, 0 warnings**).
- **`lake env lean VerifyV4_37_1.lean`**: `VERIFY_EXIT=0` (`3.6s`). Every single one of the **53 / 53** audited declarations (all 10 main theorems + 43 supporting lemmas) depends strictly on a subset of `[propext, Classical.choice, Quot.sound]` (including 1 zero-axiom lemma `matAbs_apply`), with **zero** `sorryAx`, **zero** `Lean.ofReduceBool`, and **zero** custom axioms.

### 2.2 Static Hygiene & Legacy Errata Audit
Automated static scans across `RootSystemZeroEntropy.lean` (`2,844` lines), `VerifyV4_37_1.lean` (`79` lines), and `deep_dive_v4_37_1_root_system_zero_entropy.md` (`206` lines) verified:
- **Forbidden tokens** (`sorry`, `admit`, `native_decide`, custom `axiom`, `unsafe`, `partial def`, `implemented_by`, `extern`): **0**.
- **Dead definitions**: **0** (`123 / 123` named declarations live).
- **CJK characters**: **0** across all three files.
- **Local absolute path leaks**: **0** across all three files.
- **Legacy errata verified fixed**: The old L76 prose formula typo (`2|2R|^k = 2^k`) is cleanly fixed (`|2R|^{k+1} = 2^k J`, `|R|^{k+1} = \frac{1}{2} J`, certified directly on native Mathlib `Matrix (Fin 2) (Fin 2) ℚ` in `L2394–L2408`); `route_37.md` and `v4.36.0` are completely purged; and all stated characteristic polynomials are certified natively via Mathlib `Matrix.charpoly`.

### 2.3 Independent Python Verification of All Five Root-System Censuses
An independent pure-Python generator built all five finite Weyl groups (`A_3, B_3, C_3, B_2, G_2`) from scratch via simple reflections and verified every census count in §4 (including the two `[Python-Verified]` auxiliary submultiplicativity counts for `B_2` and `G_2`):
- **$A_3$**: `|W| = 24`, zero entropy `12 / 24`, submultiplicativity equalities `116 / 576` — **100% match**.
- **$B_3$**: `|W| = 48`, zero entropy `18 / 48`, submultiplicativity equalities `236 / 2304` — **100% match**.
- **$C_3$**: `|W| = 48`, zero entropy `18 / 48`, submultiplicativity equalities `236 / 2304` — **100% match**.
- **$B_2$**: `|W| = 8`, zero entropy `6 / 8`, submultiplicativity equalities `28 / 64` — **100% match**.
- **$G_2$**: `|W| = 12`, zero entropy `6 / 12`, submultiplicativity equalities `44 / 144` — **100% match**.

### 2.4 Direct Audit of Mathematical Definitions, Quantifiers & Prose-vs-Lean Consistency
Direct inspection of all 10 main theorem statements (`L243`, `L379`, `L818`, `L1042`, `L1282`, `L1829`, `L2106`, `L2308`, `L2394`, `L2804`) confirms complete semantic fidelity with the deep-dive report:
- `gl_r_z_zero_entropy_rigidity` (`L818`) proves the complete $\mathrm{GL}_r(\mathbb{Z})$ equivalence purely combinatorially without determinants or real analysis, and `parabolic_permutation_normal_form_and_trace_bound` (`L1282`) explicitly constructs the sorting bijection `perm : Equiv.Perm (Fin r)` and universal trace bound `Matrix.trace (matAbs R ^ k) ≤ r`.
- `langlands_dual_isospectrality` (`L1042`) works for arbitrary rank `r`, arbitrary `C` with `C k k = 2`, and arbitrary positive integer diagonal symmetrizer `d`, proving zero-entropy duality purely over `ℤ` via `Equiv.sum_comp` without rational division.
- All characteristic polynomials (`X^3 - 2*X - 1`, `X^3 - 2*X^2 - 1`, `X^3 - X^2 - X + 1`, `X^3 - X^2 - X - 1`, `X^3 - 2*X^2 - 2*X - 1`, `X^2 - 2*X - 1`, `X^2 - 3*X - 1`, `X^2 - X - 1`) are proved directly on Mathlib's native `Matrix.charpoly : Polynomial ℤ`.

**Gate 2 Result**: **PASS (zero mathematical, formalization, Python-census, axiom, or hygiene defects).**

---

## 3. Live 3-Dimensional Originality Audit (Statement, Proof, Formalization)

### 3.1 Verbatim Search Queries & Scope Consulted (2026-12-01)
- **Scope**: Live web search (`search_web`) covering *Mem. Amer. Math. Soc.*, *Int. J. Bifurcation and Chaos* (OEIS `A006948`), *Math. Ann.*, arXiv, Mathlib4 documentation (`Mathlib.LinearAlgebra.RootSystem.*`, `Mathlib.LinearAlgebra.Charpoly.*`), and public Lean 4 repositories.
- **Verbatim queries**:
  1. `"Ringel" "1994" "The spectral radius of the Coxeter transformations for a generalized Cartan matrix" "Math. Ann."`
  2. `"Block" "Blokh" "Coven" "A006948" OR "zero entropy" permutation "Coxeter" OR "Weyl" OR "Langlands"`
  3. `"entrywise" OR "absolute value" "Weyl" OR "reflection representation" "spectral radius" OR "entropy" "Langlands"`
  4. `lean4 mathlib "RootSystem" "CartanMatrix" "charpoly" "zero entropy" OR "connect-the-dots" OR "Langlands"`

### 3.2 Closest Prior-Art Matches (Sorted by Relevance)

1. **L. Block, A. Blokh, & E. Coven (1995) / M. Misiurewicz & Z. Nitecki (1991) / L. Alsedà, J. Llibre, & M. Misiurewicz (2000)**
   - **URL**: `https://oeis.org/A006948` (*Int. J. Bifurcation and Chaos* **5**, 1331–1337, 1995; *Mem. Amer. Math. Soc.* **94**(456), 1991)
   - **Exact Location**: Connect-the-dots Markov transition matrix $M_\pi$, topological entropy $\log \rho(M_\pi)$, and enumeration of zero-entropy permutations (`1, 2, 4, 12, 30, ...`, OEIS `A006948`).
   - **Overlap**: Same 1D connect-the-dots transition matrix $M_\pi$ and zero-entropy permutation count (`12 / 24` at $S_4$).
   - **Substantive Difference**: Treats $M_\pi$ strictly as an unsigned 1D Markov matrix without identifying $M_\pi = |R_\pi|$ via the $A_m$ simple-root reflection representation (`M1`), without lifting zero-entropy rigidity to all of $\mathrm{GL}_r(\mathbb{Z})$ (`M4`–`M5`), without row-sign-coherence submultiplicativity (`M2`), and without extending to non-simply-laced root systems $B_2, B_3, C_3, G_2$ and Langlands-dual trace isospectrality (`M3`, `M7`–`M8`).

2. **C. M. Ringel — *"The spectral radius of the Coxeter transformations for a generalized Cartan matrix"***
   - **URL**: `https://doi.org/10.1007/bf01450490`
   - **Date**: 1994 (*Mathematische Annalen* **300**(1): 331–339)
   - **Exact Location**: Spectral radius analysis of *signed* Coxeter transformations $c = s_1 \cdots s_r$ for generalized Cartan matrices.
   - **Overlap**: Studies spectral radii of Weyl/Coxeter reflection matrices derived from generalized Cartan matrices.
   - **Substantive Difference**: Analyzes the *signed* matrix $R_C(c)$ (which for every finite Weyl group has finite order and spectral radius $1$), whereas our work analyzes the **entrywise absolute value** $|R_C(w)|$, uncovering nontrivial Perron–Frobenius entropy spectra ($X^3 - 2X^2 - 1$, $X^2 - 3X - 1$, etc.), Langlands-dual all-power trace isospectrality (`M3`), and inverse zero-entropy rigidity (`M4`).

3. **A. Berman & R. J. Plemmons (1994) / E. Seneta (2006) — Nonnegative Integer Matrices & Perron–Frobenius Theory**
   - **URL**: Standard monographs (*Nonnegative Matrices in the Mathematical Sciences*, SIAM, 1994)
   - **Overlap**: Classical Perron–Frobenius spectral characterization connecting $\rho(M) \le 1$ to SCC Frobenius normal form (`15B36`), explicitly credited in §6.1(3).
   - **Substantive Difference**: Does not formulate or prove the purely discrete $\mathrm{GL}_r(\mathbb{Z})$ unimodular rigidity equivalence `CombZeroEntropy |R| ↔ IsBlockUpperSignedPerm R ↔ CombZeroEntropy |R⁻¹|` via top-layer SCC peeling (`M4`–`M5`), nor its application to Weyl reflection entropy and `GL_2(ℚ)` sharpness (`M9a`).

4. **Mathlib4 (`Mathlib.LinearAlgebra.RootSystem.*`, `Mathlib.LinearAlgebra.Charpoly.*`)**
   - **URL**: `https://leanprover-community.github.io/mathlib4_docs/`
   - **Date**: Current (`v4.37.0-rc1`)
   - **Overlap**: Provides abstract root pairings, Cartan matrices, and `Matrix.charpoly` (reused natively here).
   - **Substantive Difference**: Contains zero formalization of connect-the-dots interval entropy, entrywise-absolute Weyl reflection entropy, Langlands-dual trace isospectrality of $|R_C(w)|$, or $\mathrm{GL}_r(\mathbb{Z})$ combinatorial zero-entropy rigidity.

### 3.3 Three-Dimensional Originality Verdict
- **Statement Originality**: **No overlap found within the scope of this search** for: (i) the exact $A_m$ simple-root reflection bridge $M_\pi = |R_\pi| = \Sigma_\pi R_\pi$ (`M1`); (ii) the $\mathrm{GL}_r(\mathbb{Z})$ combinatorial zero-entropy rigidity theorem `CombZeroEntropy |R| ↔ IsBlockUpperSignedPerm R ↔ CombZeroEntropy |R⁻¹|` with explicit sorting-permutation normal form and universal $\operatorname{tr}(|R|^k) \le r$ bound (`M4`–`M5`); (iii) arbitrary-rank Langlands-dual entrywise-absolute all-power trace isospectrality and zero-entropy duality (`M3`); (iv) the exact $A_3/B_3/C_3/B_2/G_2$ censuses with positive-entropy inverse spectral asymmetries and $\mathrm{GL}_2(\mathbb{Q})$ / $\det = 2$ sharpness boundaries (`M6`–`M9a`); and (v) the universal 2-level `IsBlockUpperSignedPerm` normal form for all $2^m$ layered permutations contrasted with pattern-containment non-closure (`M9b`).
- **Proof Originality**: **No overlap found within the scope of this search** for the telescoping half-open interval sum proving $R_{\sigma \circ \pi} = R_\pi R_\sigma$, the determinant-free & real-analysis-free inductive top-layer SCC peeling proof of `gl_r_z_zero_entropy_rigidity`, and the pure-integer cofactor divisibility proof of Langlands zero-entropy duality via `Equiv.sum_comp`.
- **Formalization Originality**: **No overlap found within the scope of this search** — first Lean 4 + Mathlib formalization of 1D connect-the-dots entropy, entrywise-absolute Weyl reflection entropy with native `Matrix.charpoly`, Langlands-dual trace isospectrality, and $\mathrm{GL}_r(\mathbb{Z})$ zero-entropy rigidity.

---

## 4. Post-Acceptance Evaluation (Dimensions 3, 4, 5)

- **Dimension 3 — Mathematical Depth & Proof Craft**: **Outstanding (Tier 1)**. The cross-domain discovery connecting 1D interval dynamics (`37E15`) directly to simple-root reflections (`20F55`) and unimodular integer matrices (`15B36`) is genuinely illuminating. The determinant-free top-layer SCC peeling proof (`peel_signed_perm_levels`), the pure-integer Langlands duality proof via `Equiv.sum_comp`, and certifying all 8 characteristic polynomials directly on native Mathlib `Matrix.charpoly` are exemplary.
- **Dimension 4 — Accessibility & Exposition (Set-Theory + Lean-Beginner Readability)**: **Exemplary**. Section 1 provides an unusually lucid beginner glossary with textbook and Mathlib entry points; the L76 prose formula typo is cleanly corrected and backed by native `Matrix (Fin 2) (Fin 2) ℚ` proofs; and §6.1 delivers a crisp, honest four-stream prior-art cut (including Ringel 1994 and `15B36` Perron–Frobenius).
- **Dimension 5 — Comparative Standing**: **Tier 1 Verified Flagship Original** — one of the signature cross-domain bridges in the v4.0 campaign (on par with `R01`, `R02`, `R06`, `R07`, `R08`, `R09`, `R10`, and `R12`).
