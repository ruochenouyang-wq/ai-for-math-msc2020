# Independent Peer-AI Acceptance Review (v4.0): Case `P4-08` (`41-2`, `ChebyshevKoopmanEquivariance`)

- **Campaign Slot**: `P4-08` (Case `41-2`, Even Track — Phase 4 Wave 2)
- **Primary → Target MSC2020 Bridge**: `41A10` (Approximation by polynomials) + `41A50` (Best approximation, Chebyshev systems) → `37E05` (Dynamical systems involving maps of the interval) + `47B33` (Composition / Koopman operators)
- **Lean 4 / Mathlib4 Artifact**: `mathlib_project_rd2/MathlibEven/V4/ChebyshevKoopmanEquivariance.lean` (`1,688` lines; `71` public theorems/lemmas + `4` private helpers + `9` public defs/instances; `0` dead definitions)
- **Axiom Audit Driver**: `mathlib_project_rd2/VerifyV4_41_2.lean` (`92` lines, `80 / 80` declarations audited: 100% of all `71` public theorems/lemmas + `9` public definitions/instances)
- **Deep Dive Report**: `mathlib_project_rd2/deep_dives_v4/deep_dive_v4_41_2_chebyshev_koopman_equivariance.md` (`239` lines, 100% English)
- **Toolchain**: `leanprover/lean4:v4.37.0-rc1` + offline Mathlib `v4.37.0-rc1`
- **Final Stage-3 Verdict**: **PASS — Tier 1 Verified Flagship Original** (Gate-2 3-item prose-sync patch re-verified clean; zero Lean changes required)

---

## 1. Executive Verdict Summary

Case `P4-08` (`41-2`, `ChebyshevKoopmanEquivariance`) passes **all** v4.0 Stage-3 acceptance gates and is accepted as a **Tier 1 Verified Flagship Original** (the **32nd** accepted v4.0 case across the campaign).

Bridging uniform and weighted $L^p$ polynomial approximation (`41A10 / 41A50`) with interval polynomial dynamics and Koopman composition operators (`37E05 / 47B33`), the module formalizes four interlocking pillars natively in Lean 4 + Mathlib4:

1. **Dihedral Averaging Projection & Exact $L^\infty$ Koopman Plateau (`M1`–`M3`)**: Proves universal polynomial pullback monotonicity $E_{m^k n}(f \circ Q^{[k]}) \le E_n(f)$ (`bestApprox_comp_iter_le`), proves the exact cosine root-of-unity averaging projection `dihedralAvg_cos` $\to$ `dihedralAvg_poly_eq_comp_T` projecting any $q \in \mathcal{P}_{mn + r}$ ($0 \le r < m$) onto $p \circ T_m$ ($p \in \mathcal{P}_n$), and establishes the exact $m$-wide flat plateau $E_{mn + r}(f \circ T_m) = E_n(f)$, its iterated $m^k$-wide form, and exact best-approximant transfer (`chebyshev_bestApprox_transfer_iff`).
2. **Genuine Mathlib4 `MeasureTheory.eLpNorm` $L^p(\mu_{\mathrm{Cheb}})$ Plateau Theorem (`M4`)**: Constructs the pushforward Chebyshev equilibrium probability measure `muCheb` on $[-1, 1]$, proves exact agreement with $\pi^{-1}$ times Mathlib's `Polynomial.Chebyshev.measureT` (`integral_muCheb_eq_inv_pi_mul_measureT`), proves Koopman measure invariance `integral_muCheb_comp_T`, wires `lpNormCheb` natively into `MeasureTheory.eLpNorm`, and proves $E_{mn + r}^{(p)}(f \circ T_m) = E_n^{(p)}(f)$ for all $1 \le p < \infty$ (`chebyshev_koopman_plateau_Lp` & `chebyshev_koopman_plateau_Lp_iter`).
3. **Exact Top-Error Leading-Coefficient Cocycle & 4-Way Rigidity Dichotomy (`M5`–`M7`)**: Built directly on Mathlib4's `Polynomial.Chebyshev.coeff_le_of_forall_abs_le_one` and `coeff_eq_iff_of_forall_abs_le_one`, proves $E_{d - 1}(P) = |\mathrm{lc}(P)| / 2^{d - 1}$ and unique best approximant `bestApprox_top_unique`, proves exact non-autonomous (`bestApprox_nonautonomous_comp_fin`) and autonomous observable (`bestApprox_iterated_poly_exact`) factorizations, and establishes the 4-way `List.TFAE` dynamical $0$-$1$ rigidity dichotomy (`chebyshev_dynamical_zero_one_dichotomy`) plus explicit doubly-exponential collapse for every $Q \ne \pm T_m$ (`nonChebyshev_doubly_exponential_collapse`).
4. **Sharp Parametric, Surjective, and Non-Autonomous Witnesses (`M8`)**: Proves the exact logistic $0$-$1$ phase transition $E_{2^k - 1}(L_\mu^{[k]}) = (\mu / 2)^{2^k - 1}$ jumping discontinuously to $1$ at the Ulam–von Neumann endpoint $\mu = 2$ (`logistic_zero_one_transition`), proves surjective cubic collapse for $Q(x) = x^3$ vs. $T_3$ (`cubic_surjective_collapse`), and proves the exact mixed-degree witness $E_5(Q_2 \circ Q_1) = 27 / 256$ (`nonautonomous_logistic_cubic_witness`).

---

## 2. Gate 1 — Mandatory Target Completion (`M1`–`M10` Item-by-Item Audit)

All `103` anchors (`inline`, `LaTeX`, and `table`) in `deep_dive_v4_41_2_chebyshev_koopman_equivariance.md` were programmatically verified against `ChebyshevKoopmanEquivariance.lean` with **`0` mismatches**.

| Item | Requirement | Verified Lean 4 Declarations & Exact Anchors | Status |
| :---: | :--- | :--- | :---: |
| **M1** | Best uniform approximation error & universal pullback monotonicity (single + iterated) | `bestApprox` (`L177`), `bestApprox_comp_le` (`L310`), `bestApprox_comp_iter_le` (`L331`) | **PASS** |
| **M2** | Dihedral / cyclic cosine averaging & Chebyshev-basis polynomial projection $\Pi_m(q) = p \circ T_m$ | `dihedralAvg_cos` (`L342`), `dihedralAvg_T_real_cos` (`L418`), `chebyshev_span_poly_le` (`L436`), `dihedralAvg_poly_eq_comp_T` (`L481`) | **PASS** |
| **M3** | Exact $L^\infty$ Koopman $m$-wide plateau, iterated plateau, & best-approximant transfer iff | `chebyshev_koopman_plateau_Linf` (`L551`), `chebyshev_koopman_plateau_Linf_iter` (`L612`), `chebyshev_bestApprox_transfer_iff` (`L620`) | **PASS** |
| **M4** | Genuine Mathlib4 `MeasureTheory.eLpNorm` Chebyshev-weighted $L^p(\mu_{\mathrm{Cheb}})$ plateau ($1 \le p < \infty$, NO discrete proxy) | `muCheb` (`L641`), `isProbabilityMeasure_muCheb` (`L644`), `integral_muCheb_eq_inv_pi_mul_measureT` (`L682`), `integral_muCheb_comp_T` (`L723`), `lpNormCheb` (`L767`), `lpNormCheb_comp_T` (`L796`), `bestApproxLp` (`L807`), `chebyshev_koopman_plateau_Lp` (`L835`), `chebyshev_koopman_plateau_Lp_iter` (`L1001`) | **PASS** |
| **M5** | Exact top-error leading-coefficient formula $E_{d-1}(P) = |\mathrm{lc}(P)| / 2^{d-1}$ & unique best approximant | `bestApprox_top_eq_leadingCoeff` (`L1025`), `bestApprox_top_eq_leadingCoeff_zpow` (`L1101`), `bestApprox_top_unique` (`L1111`) | **PASS** |
| **M6** | Exact non-autonomous (`Fin (k+1)`) & autonomous iterated polynomial factorization laws | `bestApprox_top_comp` (`L1184`), `nonautonomousComp` (`L1207`), `bestApprox_nonautonomous_comp` (`L1214`), `bestApprox_nonautonomous_comp_fin` (`L1257`), `bestApprox_iterated_self_exact` (`L1351`), `bestApprox_iterated_poly_exact` (`L1376`) | **PASS** |
| **M7** | 4-way `List.TFAE` Chebyshev dynamical $0$-$1$ rigidity dichotomy & doubly-exponential collapse | `bestApprox_selfMap_le_one_and_eq_iff` (`L1399`), `chebyshev_dynamical_zero_one_dichotomy` (`L1446`), `nonChebyshev_doubly_exponential_collapse` (`L1504`) | **PASS** |
| **M8** | Logistic $0$-$1$ phase transition at $\mu = 2$, surjective cubic $x^3$-vs.-$T_3$ collapse, & $27/256$ non-autonomous witness | `logisticPoly` (`L1524`), `logisticPoly_two_eq_neg_T2` (`L1551`), `logistic_zero_one_transition` (`L1559`), `cubic_surjective_collapse` (`L1605`), `nonautonomous_logistic_cubic_witness` (`L1667`) | **PASS** |
| **M9–M10** | Clean build, 100% public `#print axioms`, static hygiene, live-verified references, & `README.md` sync | `VerifyV4_41_2.lean` (`L1–L92`), `deep_dive_v4_41_2_chebyshev_koopman_equivariance.md` (`L1–L239`), `mathlib_project_rd2/README.md` | **PASS** |

---

## 3. Gate 2 — Mathematical Correctness, Isolated Build, Axioms, Python & Live Citation Audit

### 3.1 Definitions, Quantifiers & Gate-2 Prose-Sync Audit
- **`M4` (`L641–L1001`)**: `muCheb` is a genuine pushforward `Measure ℝ` with `IsProbabilityMeasure muCheb`, proved equal to `Real.pi⁻¹ • Polynomial.Chebyshev.measureT` on continuous functions, and `lpNormCheb p g := (eLpNorm g (ENNReal.ofReal p) muCheb).toReal` uses Mathlib4's native `MeasureTheory.eLpNorm` directly.
- **`M7` (`L1446–L1519`)**: `chebyshev_dynamical_zero_one_dichotomy` proves the genuine 4-way `List.TFAE` linking $Q = \pm T_m$, full $m$-wide Koopman plateau equivariance for all $f \in C([-1, 1])$, $E_{m - 1}(Q) = 1$, and non-vanishing $\neg \mathrm{Tendsto} (k \mapsto E_{m^k - 1}(Q^{[k]})) \mathrm{atTop} (\mathcal{N}\ 0)$.
- **Gate-2 Prose-Sync Patch Verification**: Our line-by-line theorem-signature audit caught three prose discrepancies in `deep_dive_v4_41_2_chebyshev_koopman_equivariance.md` (Lines 26 & 173–177 misstating the 4-way `List.TFAE`, Lines 27 & 178 overstating an extra observable conjunct inside `L1504`, and Line 199 citing unverified `"Abstract no. 285"` on Ulam–von Neumann 1947). R&D #2 patched all three cleanly (zero Lean changes needed); re-verification confirmed exact alignment with `L1446–L1519` and verified bibliographic metadata.

### 3.2 Isolated Clean Build & Axiom Audit
An isolated clean copy of `mathlib_project_rd2` was built in a temporary directory with all `MathlibEven` artifacts excluded so `MathlibEven.V4.ChebyshevKoopmanEquivariance` compiled from scratch:
- **Build Command**: `lake build MathlibEven.V4.ChebyshevKoopmanEquivariance`
  - Result: **`BUILD_EXIT=0`** (`5.15s` wall time; `✔ [7177/7178] Built MathlibEven.V4.ChebyshevKoopmanEquivariance (2.9s)`; `7,178` jobs; **`0` errors, `0` warnings**).
- **Axiom Audit Command**: `lake env lean VerifyV4_41_2.lean`
  - Result: **`VERIFY_EXIT=0`** (`4.63s`).
  - Coverage: **`80 / 80`** declarations (`71 / 71` public theorems/lemmas — `0` missing — plus `9` public definitions/instances).
  - Axiom Footprint: Every declaration depends strictly on `[propext, Classical.choice, Quot.sound]`; **`0`** `sorryAx`, **`0`** `Lean.ofReduceBool`, **`0`** custom axioms.
- **Static Hygiene**:
  - `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom `axiom`, `0` `opaque`, `0` `unsafe`, `0` `partial def`, `0` `maxHeartbeats`, `0` `maxRecDepth`, `0` `implemented_by`, `0` `extern`.
  - `0` dead definitions; `0` CJK characters; `0` local home-directory path leaks.

### 3.3 Independent Python Verification
An independent Python 3 stdlib script verified dihedral cosine averaging for all $m \in \{2, 3, 4, 5\}$ and $0 \le j \le 3m$, exact logistic rates $(\mu / 2)^{2^k - 1}$, exact cubic collapse $(1/4)^{(3^k - 1)/2}$, and the exact mixed-degree non-autonomous value $E_5(Q_2 \circ Q_1) = 27 / 256$.

### 3.4 Live Bibliographic Verification (`4 / 4` Exact Match)
Every citation in Section 5.1 of `deep_dive_v4_41_2_chebyshev_koopman_equivariance.md` was verified live via web search:
1. **T. J. Rivlin (1990)**, *Chebyshev Polynomials: From Approximation Theory to Algebra and Number Theory*, 2nd ed., Pure and Applied Mathematics (Wiley-Interscience), John Wiley & Sons, New York — **VERIFIED EXACT**.
2. **V. Totik (2001)**, *"Polynomial inverse images and polynomial inequalities"*, *Acta Mathematica* **187**(1), 139–160, DOI `10.1007/BF02392833` — **VERIFIED EXACT**.
3. **F. Peherstorfer (2001)**, *"Deformation of minimal polynomials and approximation of several intervals by an inverse polynomial mapping"*, *Journal of Approximation Theory* **111**(2), 180–195, DOI `10.1006/jath.2001.3571` — **VERIFIED EXACT**.
4. **S. M. Ulam & J. von Neumann (1947)**, *"On combination of stochastic and deterministic processes"*, *Bulletin of the American Mathematical Society* **53**(11), p. 1120 — **VERIFIED EXACT**.

---

## 4. Live 3-Dimensional Originality Audit

### 4.1 Verbatim Queries & Search Scope
- **Stage-1 & Stage-3 Live Web Searches**:
  1. `"best uniform approximation" OR "best polynomial approximation" "T_m" "f(T_m" OR "f ∘ T_m" "E_n"`
  2. `"Peherstorfer" OR "Totik" "polynomial inverse image" "Chebyshev" "best approximation" "E_n"`
  3. `"Rivlin" "Chebyshev Polynomials" "f(T_m" OR "f(T_k" OR "composition" "best approximation"`
  4. Live DOI and citation verification for Totik (2001, `10.1007/BF02392833`), Peherstorfer (2001, `10.1006/jath.2001.3571`), Ulam & von Neumann (1947), and Rivlin (1990).
- **Local Mathlib4 Repository Check (`v4.37.0-rc1`)**: Mathlib4 provides `Polynomial.Chebyshev` (`T_real_cos`, `T_mul`, `Extremal`, `measureT`), with **`0`** files on `bestApprox`, `bestApproxLp`, dihedral Reynolds averaging, Koopman plateaus, or dynamical $0$-$1$ rigidity.

### 4.2 Three-Dimensional Originality Verdict
1. **Statement Originality (High — Tier 1 Flagship)**: Unifying exact finite-degree $m$-wide $L^\infty$ and $L^p(\mu_{\mathrm{Cheb}})$ Koopman plateau equivariance ($E_{mn+r}(f \circ T_m) = E_n(f)$), the exact non-autonomous top-error multiplicative cocycle (`bestApprox_nonautonomous_comp_fin`), the 4-way `List.TFAE` dynamical $0$-$1$ rigidity dichotomy characterizing $\pm T_m$, and the discontinuous logistic transition at the Ulam–von Neumann endpoint $\mu = 2$ goes cleanly beyond Rivlin (1990), Totik (2001), Peherstorfer (2001), and Ulam–von Neumann (1947).
2. **Proof-Technique Originality (High)**: Single unified dihedral cosine projection driving both $L^\infty$ and native `MeasureTheory.eLpNorm` $L^p(\mu_{\mathrm{Cheb}})$ plateaus via discrete Jensen + $2\pi$-periodic integral shift invariance, paired with exact leading-coefficient cocycle induction.
3. **Formalization Originality (High — Fully Mathlib-Native)**: First Lean 4 / Mathlib4 formalization of uniform and `eLpNorm`-weighted Chebyshev best approximation, Koopman plateau equivariance, and dynamical $0$-$1$ approximation rigidity (`1,688` LOC, `2.9s` compile time, `80/80` clean axioms).

---

## 5. Post-Acceptance Evaluation (Dimensions 3–5)

- **Dimension 3 — Mathematical Significance & Depth (`9.2 / 10`)**: Connects classical Chebyshev approximation (`41A10/41A50`) with interval Koopman dynamics and ergodic equilibrium measures (`37E05/47B33`) via a sharp $0$-$1$ phase transition at $\mu = 2$ and exact $m$-wide $L^\infty$/$L^p$ plateaus.
- **Dimension 4 — Structural Generalizability & Mathlib4 Engineering (`9.5 / 10`)**: Genuine `MeasureTheory.eLpNorm` over pushforward `muCheb` matched to `Polynomial.Chebyshev.measureT`, clean `Fin (k + 1)` non-autonomous factorization, `List.TFAE`, `Filter.Tendsto`, `2.9s` build, and `100%` (`80/80`) public axiom audit.
- **Dimension 5 — Presentation, Rigor & Attribution (`9.5 / 10`)**: Clean beginner glossary, `103/103` exact anchors, `4/4` verified references with DOIs, and exact post-patch alignment between prose and formalized theorem statements.

---

## 6. Final Verdict

**ACCEPTED — PASS (Tier 1 Verified Flagship Original)**
- Ready for Coordinator Stage-4 cross-check and GitHub publication.
