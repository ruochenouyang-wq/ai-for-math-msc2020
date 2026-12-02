# Independent Peer-AI Acceptance Review (v4.0): Case `P4-06` (`26-1`, `BracketMeanAggregation`)

- **Campaign Slot**: `P4-06` (Case `26-1`, Odd Track — Phase 4 Wave 2)
- **Primary → Target MSC2020 Bridge**: `26E60` (Means) + `26D15` (Inequalities for real functions) → `91B14` (Social choice / sequential agenda-controlled compromise aggregation) + `05C05` (Rooted full binary trees / tournament brackets)
- **Lean 4 / Mathlib4 Artifact**: `mathlib_project/MathlibProject/V4/BracketMeanAggregation.lean` (`2,468` lines, `85` declarations: `54` theorems, `29` definitions, `1` inductive, `1` structure; `0` dead definitions)
- **Axiom Audit Driver**: `mathlib_project/VerifyV4_26_1.lean` (`50` lines, `29 / 29` top-level theorems & core lemmas audited across `M1–M9`)
- **Deep Dive Report**: `mathlib_project/deep_dives_v4/deep_dive_v4_26_1_bracket_mean_aggregation.md` (`237` lines, 100% English; byte-identical to Standing Rule #4 mirror `workspace/deep_dives/deep_dive_26_1_bracket_mean_aggregation.md`)
- **Toolchain**: `leanprover/lean4:v4.37.0-rc1` + offline Mathlib `v4.37.0-rc1`
- **Final Stage-3 Verdict**: **PASS — Tier 1 Verified Flagship Original** (First-pass clean; zero rework required; special commendation for scientific-integrity concavity refutation + genuine globally concave repair in `M8`)

---

## 1. Executive Verdict Summary

Case `P4-06` (`26-1`, `BracketMeanAggregation`) passes **all** v4.0 Stage-3 acceptance gates on the first submission and is accepted as a **Tier 1 Verified Flagship Original**.

Going strictly beyond the classical Kolmogorov–Nagumo–Aczél bisymmetry locus where quasi-arithmetic means linearize on arbitrary full binary trees, the module builds a complete local, global, and structural theory of binary-tree mean aggregation in Lean 4 + Mathlib4:

1. **Universal Kraft Linearization & Caterpillar Extremality (`M1`)**: Proves $\sum 2^{-d_i} = 1$ on `BinTree α`, exact linearization `quasiArith_tree_eval`, balanced-seeding invariance `quasiArith_balanced_invariant`, and global caterpillar extremality $C_{\min}(x) \le M_\varphi(T; x) \le C_{\max}(x)$ for **all** $n \ge 1$ and **all** full binary trees via the structural merge inequality `catMaxLin_split_le`.
2. **Universal Degree-1 Homogeneity Rigidity (`M2`)**: Proves without even assuming symmetry that $x_1 x_4 = x_2 x_3 \implies B_{\mathrm{adj}}(M; x) = B_{\mathrm{int}}(M; x)$ for every positive degree-1 homogeneous binary mean (`homogeneous_geom_proportion_adj_eq_int`).
3. **Fourth-Order Bisymmetry Curvature $\mathcal{B}(M) = 8 c_2^3 + 3 c_4$ & Five-Family Atlas (`M3`–`M4`)**: Proves exact polynomial cancellation of orders $\varepsilon^{1,2,3,5}$, derives both the $o(\varepsilon^4)$ expansion under `ContDiff ℝ 4 h` and the $O(\varepsilon^6)$ refinement, and establishes exact $O(t^6)$ log-profiles and closed-form curvatures for power means ($\mathcal{B}(M_p) = 0$), Heronian means ($\mathcal{B}(H_\omega) = \frac{\omega(\omega-2)}{64(2+\omega)^3}$), arithmetic–harmonic blends ($\mathcal{B}(M_\theta) = \frac{\theta(1-\theta)(5-4\theta)}{32}$), and the opposite-sign Stolarsky dual pair $\mathcal{B}(L) = -\frac{1}{2160}$, $\mathcal{B}(I) = +\frac{1}{2160}$.
4. **Global Ordered-Bisymmetry Trichotomy & Bernstein Factorization (`M5`–`M6`)**: Lifts local curvature to unconditional global theorems on $(0, \infty)^4$: exact $(\omega^2 - 4)$ Heronian polynomial factorizations establishing the global trichotomy at $\omega = 2$ + geometric-proportion iff rigidity (`heronian_global_trichotomy_and_rigidity`), and an original degree-3 Bernstein-basis rational factorization proving global polarized dominance $B_{\mathrm{adj}} \le B_{\mathrm{int}} < B_{\mathrm{pol}}$ for all $\theta \in (0, 1)$ (`arithHarmonic_global_polarized_dominance`).
5. **Caterpillar Breakdown, Scientific-Integrity Concavity Repair & 8-Leaf Seeding Failure (`M7`–`M9`)**: Proves $C_{\max} < B_{\mathrm{pol}}$ for $M_{1/20}$ on both boundary and strictly positive tuples plus the exact `Filter.Tendsto ... (𝓝[>] 0) (𝓝 2)` limit (`M7`); formally **refutes** concavity of the initial draft piecewise formula (`draft_piecewise_not_concave`) and constructs a genuinely **globally concave** (`ConcaveOn ℝ Set.univ`), symmetric, idempotent, strictly increasing, degree-1 homogeneous family `concaveMean k` ($k \ge 4$) whose ratio $B_{\mathrm{pol}} / C_{\max}$ diverges `Tendsto ... atTop atTop` on both boundary (`k(k+1)/(2(2k+1))`) and strictly positive (`(k⁴+k³+1)/(4k²(k+1))`) inputs (`M8`); and proves strict 8-leaf breakdown of greedy assortative seeding for $H_1$ on both repeated-pair and strictly distinct positive 8-tuples (`M9`).

---

## 2. Gate 1 — Mandatory Target Completion (`M1`–`M10` Item-by-Item Audit)

All `85 / 85` markdown `#L` anchors in `deep_dive_v4_26_1_bracket_mean_aggregation.md` were programmatically verified against `BracketMeanAggregation.lean` with **`0` mismatches**.

| Item | Requirement | Verified Lean 4 Declarations & Exact Anchors | Status |
| :---: | :--- | :--- | :---: |
| **M1** | Rooted full binary trees, Kraft identity, quasi-arithmetic linearization, balanced invariance, universal caterpillar extremality for all $n \ge 1$ | `BinTree` (`L68`), `kraft_sum_eq_one` (`L137`), `quasiArith_tree_eval` (`L193`), `quasiArith_balanced_invariant` (`L208`), `catMaxLin_split_le` (`L320`), `dyadicSum_le_catMaxLin` (`L390`), `catMinLin_le_dyadicSum` (`L415`), `quasiArith_caterpillar_extremal` (`L443`) | **PASS** |
| **M2** | Universal degree-1 homogeneity geometric-proportion identity $x_1 x_4 = x_2 x_3 \implies B_{\mathrm{adj}} = B_{\mathrm{int}}$ | `bAdj` (`L511`), `bInt` (`L514`), `bPol` (`L517`), `homogeneous_geom_proportion_adj_eq_int` (`L525`) | **PASS** |
| **M3** | Fourth-order bisymmetry curvature $\mathcal{B}(M) = 8 c_2^3 + 3 c_4$ with $\varepsilon^{1,2,3,5}$ cancellation ($o(\varepsilon^4)$ under `ContDiff ℝ 4` + $O(\varepsilon^6)$) | `bisymCurvature` (`L608`), `bracketCorePoly_exact_diffs` (`L628`), `even_contDiff_four_isLittleO` (`L856`), `bisymmetry_curvature_fourth_order_expansion` (`L901`), `bisymmetry_curvature_sixth_order_expansion` (`L962`) | **PASS** |
| **M4** | Exact $O(t^6)$ log-profiles and closed-form curvatures for $M_p$, $H_\omega$, $M_\theta$, $L$, $I$ | `powerMean_logProfile_isBigO6` (`L1184`), `heronianMean_logProfile_isBigO6` (`L1224`), `arithHarmonicMean_logProfile_isBigO6` (`L1243`), `logMean_logProfile_isBigO6` (`L1332`), `identricMean_logProfile_isBigO6` (`L1352`), `bisymmetry_curvature_closed_forms` (`L1422`) | **PASS** |
| **M5** | Exact $(\omega^2 - 4)$ Heronian factorizations & complete global ordered-bisymmetry trichotomy at $\omega = 2$ + iff rigidity | `heronian_poly_id_adj_int` (`L1459`), `heronian_poly_id_int_pol` (`L1470`), `heronian_sqrt_sign_iff` (`L1514`), `heronian_global_trichotomy_and_rigidity` (`L1549`) | **PASS** |
| **M6** | Global polarized dominance $B_{\mathrm{adj}} \le B_{\mathrm{int}} < B_{\mathrm{pol}}$ & iff rigidity for $M_\theta$ ($\theta \in (0, 1)$) | `arithHarmonic_pair_diff_bernstein` (`L1756`), `arithHarmonic_adj_le_int_of_ordered` (`L1823`), `arithHarmonic_global_polarized_dominance` (`L1877`) | **PASS** |
| **M7** | Caterpillar breakdown $B_{\mathrm{pol}} > C_{\max}$ for $M_{1/20}$ (boundary + strictly positive) & exact `Filter.Tendsto` limit $2$ as $\theta \to 0^+$ | `catMax4` (`L520`), `arithHarmonic_caterpillar_breakdown_and_limit_two` (`L1917`) | **PASS** |
| **M8** | Genuinely globally concave (`ConcaveOn ℝ Set.univ`) symmetric homogeneous strictly increasing family `concaveMean k` ($k \ge 4$) with $B_{\mathrm{pol}}/C_{\max} \to +\infty$ + formal refutation of draft formula's concavity | `concaveMean` (`L2004`), `concaveMean_properties` (`L2011`), `concave_mean_unbounded_ratio` (`L2086`), `draftPiecewiseMean` (`L2294`), `draft_piecewise_not_concave` (`L2298`) | **PASS** |
| **M9** | Strict 8-leaf breakdown of greedy assortative seeding for $H_1$ (repeated-pair + strictly distinct positive witnesses) | `heronian1_mono` (`L2314`), `bal8` (`L2323`), `eight_leaf_heronian_greedy_breakdown` (`L2333`) | **PASS** |
| **M10** | Full clean build, axiom audit, 13-rule static hygiene, live-verified bibliography, Standing Rule #4 mirror & README sync | `VerifyV4_26_1.lean` (`L1–L50`), `deep_dive_v4_26_1_bracket_mean_aggregation.md` (`L1–L237`), `workspace/deep_dives/deep_dive_26_1_bracket_mean_aggregation.md` (byte-identical) | **PASS** |

---

## 3. Gate 2 — Mathematical Correctness, Isolated Build, Axioms, Python & Live Citation Audit

### 3.1 Definitions, Quantifiers & Non-Vacuity Inspection
- **`M1` (`L68–L443`)**: `quasiArith_caterpillar_extremal` quantifies universally over arbitrary sorted lists `x :: xs`, arbitrary trees `t : BinTree ℝ` with `t.leaves.Perm (x :: xs)`, and any `QuasiArithSpec I J φ φInv` with monotone `φ`, `φInv` — zero hidden length restrictions.
- **`M3` (`L901`, `L962`)**: Uses genuine Mathlib4 `ContDiff ℝ 4 h`, `iteratedDeriv`, `=o[𝓝 0]`, and `=O[𝓝 0]` — zero formal power-series proxies.
- **`M5`–`M6` (`L1549`, `L1877`)**: Quantify universally over all `ω > 0` / `θ ∈ (0, 1)` and all `0 < x₁ < x₂ < x₃ < x₄`, with exact algebraic iff rigidity (`x₁ * x₄ = x₂ * x₃`).
- **`M8` (`L2004–L2300`)**: Outstanding mathematical rigor — caught that the scout's draft piecewise formula fails concavity on `(0, ∞)²` (`draft_piecewise_not_concave` proves `¬ ConcaveOn ℝ (Set.Ioi 0 ×ˢ Set.Ioi 0) ...`), replaced it with the pointwise minimum of three linear functionals `concaveMean k` (`k ≥ 4`), proved `ConcaveOn ℝ Set.univ`, symmetry, idempotence, positive homogeneity, and strict monotonicity in `concaveMean_properties`, and proved exact closed-form `Tendsto ... atTop atTop` divergence on strictly positive inputs `(k⁻⁷, k⁻², k⁻², 1)` as well as `(0, k⁻², k⁻², 1)`.

### 3.2 Isolated Clean Build & Axiom Audit
An isolated clean copy of `mathlib_project` was built in a temporary directory with all `MathlibProject` artifacts excluded so `MathlibProject.V4.BracketMeanAggregation` compiled from scratch:
- **Build Command**: `lake build MathlibProject.V4.BracketMeanAggregation`
  - Result: **`BUILD_EXIT=0`** (`85.76s` wall time; `✔ [7163/7164] Built MathlibProject.V4.BracketMeanAggregation (84s)`; `7,164` jobs; **`0` errors, `0` warnings**).
- **Axiom Audit Command**: `lake env lean VerifyV4_26_1.lean`
  - Result: **`VERIFY_EXIT=0`** (`4.45s`).
  - Coverage: **`29 / 29`** top-level theorems and core lemmas across `M1–M9`.
  - Axiom Footprint: Every declaration depends strictly on `[propext, Classical.choice, Quot.sound]`; **`0`** `sorryAx`, **`0`** `Lean.ofReduceBool`, **`0`** custom axioms.
- **Static Hygiene & Standing Rule #4 Mirror**:
  - `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom `axiom`, `0` `unsafe`, `0` `partial def`, `0` `maxHeartbeats`, `0` `maxRecDepth`, `0` `implemented_by`, `0` `extern`.
  - `0` dead definitions; `0` CJK characters; `0` local home-directory path leaks across Lean, Verify, Deep Dive, Mirror, and `mathlib_project/README.md`.
  - Standing Rule #4 mirror check: `deep_dive_v4_26_1_bracket_mean_aggregation.md` and `workspace/deep_dives/deep_dive_26_1_bracket_mean_aggregation.md` are **byte-identical** (`44,469` bytes).

### 3.3 Independent Python Verification
An independent Python 3 stdlib script (`fractions.Fraction` + `math`) verified all headline formulas and concrete witnesses:
1. **Curvature Atlas (`M4`)**: Verified `8 c₂³ + 3 c₄` exact rational identities for $M_p$ (`0`), $H_\omega$ (`ω(ω-2)/(64(2+ω)³)`), $M_\theta$ (`θ(1-θ)(5-4θ)/32`), $L$ (`-1/2160`), and $I$ (`+1/2160`).
2. **Concavity Refutation & Repair (`M8`)**: Confirmed `draft_M(4, 1/2, 1) + draft_M(4, 3/2, 1) = 159/64 > 2`, and confirmed exact ratios `k(k+1)/(2(2k+1))` on `(0, k⁻², k⁻², 1)` and `(k⁴+k³+1)/(4k²(k+1))` on `(k⁻⁷, k⁻², k⁻², 1)` for `k ∈ {4, 5, 6, 10}`.
3. **8-Leaf Heronian Breakdown (`M9`)**: Verified `bal8(H₁; 1,1,100,100,400,400,1600,1600) = 385.3883 < 385.5 < 385.6 < 386.1177 = bal8(H₁; 1,1,100,400,100,400,1600,1600)` and strictly distinct `386.8026 < 387.0 < 387.3 < 387.5761`.

### 3.4 Live Bibliographic Verification (`10 / 10` Exact Match)
Every single citation in Section 7 of `deep_dive_v4_26_1_bracket_mean_aggregation.md` was verified live via web search:
1. **J. Aczél (1948)**, *Bull. Amer. Math. Soc.* **54**(4), 392–400 — **VERIFIED EXACT**.
2. **P. S. Bullen (2003)**, *Handbook of Means and Their Inequalities*, Math. Appl. Vol. 560, Kluwer/Springer — **VERIFIED EXACT**.
3. **M. Grabisch, J.-L. Marichal, R. Mesiar, & E. Pap (2009)**, *Aggregation Functions*, Encyc. Math. Appl. Vol. 127, Cambridge Univ. Press — **VERIFIED EXACT**.
4. **A. N. Kolmogorov (1930)**, *Atti R. Accad. Naz. Lincei, Rend.* **12**, 388–391 — **VERIFIED EXACT**.
5. **L. G. Kraft (1949)**, *A Device for Quantizing, Grouping, and Coding Amplitude-Modulated Pulses*, M.S. Thesis, Dept. of Electrical Engineering, MIT — **VERIFIED EXACT**.
6. **J. Matkowski & Z. Páles (2015)**, *Acta Sci. Math. (Szeged)* **81**(3–4), 447–456 (`arXiv:1501.02857`) — **VERIFIED EXACT**.
7. **J. Matkowski & P. Pasteczka (2020)**, *Aequationes Math.* **94**(3), 405–414 — **VERIFIED EXACT**.
8. **B. McMillan (1956)**, *IRE Trans. Inform. Theory* **2**(4), 115–116 — **VERIFIED EXACT**.
9. **M. Nagumo (1930)**, *Japan. J. Math.* **7**, 71–79 — **VERIFIED EXACT**.
10. **K. B. Stolarsky (1975)**, *Math. Mag.* **48**(2), 87–92 — **VERIFIED EXACT**.

---

## 4. Live 3-Dimensional Originality Audit

### 4.1 Verbatim Queries & Search Scope
- **Stage-1 & Stage-3 Live Web Searches**:
  1. `"bisymmetry" ("fourth-order" OR "curvature" OR "Heronian" OR "caterpillar" OR "binary tree") "mean" Matkowski Pales OR Pasteczka OR Daroczy OR Aczel`
  2. `"M(M(x,y),M(z,w))" "Heronian" OR "logarithmic mean" OR "identric" OR "ordered bisymmetry" OR "1/2160"`
  3. Live citation-verification queries across all 10 references (Aczél 1948, Bullen 2003, Grabisch et al. 2009, Kolmogorov 1930, Kraft 1949, Matkowski–Páles 2015, Matkowski–Pasteczka 2020, McMillan 1956, Nagumo 1930, Stolarsky 1975).
- **Local Mathlib4 Repository Check (`v4.37.0-rc1`)**: Zero files on quasi-arithmetic means, bisymmetry curvature, Heronian/identric/Stolarsky means, or binary-tree caterpillar optimality.

### 4.2 Three-Dimensional Originality Verdict
1. **Statement Originality (High — Tier 1 Flagship)**: Discovering the universal fourth-order bisymmetry curvature invariant $\mathcal{B}(M) = 8 c_2^3 + 3 c_4$ (with exact opposite-sign Stolarsky duality $\mathcal{B}(L) = -\mathcal{B}(I) = -1/2160$), lifting it globally to the exact $(\omega^2 - 4)$ Heronian trichotomy and the exact Bernstein-basis $M_\theta$ polarized dominance law, proving unbounded $B_{\mathrm{pol}} / C_{\max} \to +\infty$ for a genuinely globally concave symmetric homogeneous mean family, and refuting 8-leaf greedy assortative optimality for $H_1$ constitute an original, cohesive cross-domain research contribution beyond Aczél (1948), Bullen (2003), Grabisch et al. (2009), and Matkowski–Páles (2015).
2. **Proof-Technique Originality (High)**: Highlights include the variable-length structural merge engine `catMaxLin_split_le`, the exact degree-3 Bernstein-basis rational factorization `arithHarmonic_pair_diff_bernstein`, the `ContDiff ℝ 4` + `O(t⁶)` asymptotic propagation machinery, and the scientific-integrity concavity refutation + globally concave three-plane minimum repair `concaveMean k`.
3. **Formalization Originality (High — Fully Mathlib-Native)**: First Lean 4 / Mathlib4 formalization of bracket-tree mean aggregation, fourth-order bisymmetry curvature, global Heronian & arithmetic–harmonic ordered-bisymmetry laws, and globally concave caterpillar breakdown (`2,468` LOC, `0` `sorry`, `0` `native_decide`, `29 / 29` clean axioms).

---

## 5. Post-Acceptance Evaluation (Dimensions 3–5)

- **Dimension 3 — Mathematical Significance & Depth (`9.5 / 10`)**: Unifies classical functional equations (`26E60`), global algebraic inequalities (`26D15`), asymptotic Taylor analysis, convex geometry (`ConcaveOn`), and binary-tree agenda control (`05C05 / 91B14`) with unexpected phenomena ($\mathcal{B}(L) = -\mathcal{B}(I)$, unbounded concave gap, 8-leaf greedy breakdown).
- **Dimension 4 — Structural Generalizability & Mathlib4 Engineering (`9.5 / 10`)**: Arbitrary full binary trees of all sizes `n ≥ 1`, universal `ContDiff ℝ 4` / `=o[𝓝 0]` / `=O[𝓝 0]` / `Filter.Tendsto` / `ConcaveOn ℝ Set.univ` proofs, zero `maxHeartbeats` overrides, and 100% clean build.
- **Dimension 5 — Presentation, Scientific Integrity & Attribution (`10 / 10`)**: Exemplary scientific honesty in catching, formally disproving, and cleanly repairing the scout's non-concave draft formula, paired with `85/85` exact `#L` anchors and `10/10` DOI-verified references.

---

## 6. Final Verdict

**ACCEPTED — PASS (Tier 1 Verified Flagship Original)**
- Ready for Coordinator Stage-4 cross-check and GitHub publication.
