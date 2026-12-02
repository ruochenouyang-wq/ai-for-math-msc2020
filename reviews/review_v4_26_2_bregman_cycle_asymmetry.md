# Independent Peer-AI Acceptance Review (v4.0): Case `P4-07` (`26-2`, `BregmanCycleAsymmetry`)

- **Campaign Slot**: `P4-07` (Case `26-2`, Odd Track — Phase 4 Wave 2)
- **Primary → Target MSC2020 Bridge**: `26A51` (Convexity of real functions) + `26A24` (Differentiation and mean value theorems) → `94A17` (Information-theoretic divergences / cyclic KL asymmetry) + `90C25` (Bregman proximal optimization symmetry coefficients) + `52A10` (Planar signed polygon area)
- **Lean 4 / Mathlib4 Artifact**: `mathlib_project/MathlibProject/V4/BregmanCycleAsymmetry.lean` (`2,774` lines, `53` declarations: `37` theorems, `14` defs, `2` structures; `0` dead definitions)
- **Axiom Audit Driver**: `mathlib_project/VerifyV4_26_2.lean` (`50` lines, `29 / 29` audited declarations across `M1–M9`)
- **Deep Dive Report**: `mathlib_project/deep_dives_v4/deep_dive_v4_26_2_bregman_cycle_asymmetry.md` (`167` lines, 100% English; byte-identical to Standing Rule #4 mirror `workspace/deep_dives/deep_dive_26_2_bregman_cycle_asymmetry.md`)
- **Toolchain**: `leanprover/lean4:v4.37.0-rc1` + offline Mathlib `v4.37.0-rc1`
- **Final Stage-3 Verdict**: **PASS — Tier 1 Verified Flagship Original** (First-pass clean; zero rework required)

---

## 1. Executive Verdict Summary

Case `P4-07` (`26-2`, `BregmanCycleAsymmetry`) passes **all** v4.0 Stage-3 acceptance gates on the first submission and is accepted as a **Tier 1 Verified Flagship Original** (the **31st** accepted v4.0 case across the campaign).

Rather than stopping at the naive quadratic-sandwich asymmetry ceiling $\kappa = M / m$ for $m$-strongly convex, $M$-smooth Bregman generators, this module establishes the complete sharp geometric, analytic, and cyclic asymmetry theory in Lean 4 + Mathlib4:

1. **Curvature Pinching & Universal $1/\sqrt{\kappa}$ Law in Every Inner Product Space (`M1`–`M3`)**: Proves exact equivalence between uniform derivative slope pinching (`CurvaturePinched G m M`) and Mathlib4 `StrongConvexOn Set.univ m G` plus $M$-smoothness (`curvaturePinched_iff_strongConvex_and_smooth`), proves the exact $1/\sqrt{\kappa} \le D_G(x \| y)/D_G(y \| x) \le \sqrt{\kappa}$ law via a 6-line Fundamental Theorem of Calculus linear-envelope exact square (`bregman_normalized_sqrt_kappa`, `bregman_single_edge_sqrt_kappa_bound`), lifts it unconditionally to **every** `[NormedAddCommGroup E] [InnerProductSpace ℝ E]` via 1D line slices (`bregman_innerProduct_sqrt_kappa_bound`), and certifies exact sharpness on the $C^1$ piecewise-quadratic kernel `piecewiseQuadKernel κ` (`piecewiseQuadKernel_sharpness`).
2. **Exact Bregman–Shoelace Signed-Area Law, Quadratic Rigidity, & Legendre Orientation Duality (`M4`–`M6`)**: Proves $\mathcal{C}_G^-(x) - \mathcal{C}_G^+(x) = \sum_{i \in \mathrm{Fin}\,n}(x_i G'(x_{i+1}) - x_{i+1} G'(x_i))$ for arbitrary $n$-cycles (`bregman_cycle_shoelace_identity`), 2-cycle symmetry, exact $n = 3$ global quadratic rigidity (`bregman_three_cycle_quadratic_rigidity`), strict 3-convex vs. 3-concave sign splitting (`bregman_three_cycle_sign_splitting`), and exact Legendre orientation-reversal cycle duality (`bregman_legendre_cycle_duality`), explicitly instantiated on both $(e^x, y \ln y - y)$ and $(x^3, 2(y/3)^{3/2})$.
3. **Sharp 3-Cycle Bound & Exact Cauchy–Schwarz Odd-Cycle Hierarchy (`M7`–`M8`)**: Via the exact bilinear triangular decomposition (`cycle_triangular_sums`), monotone-weight threshold linearization, and Cauchy–Schwarz (`odd_cycle_quad_form_nonpos`), proves that every non-constant 3-cycle (arbitrary ordering!) obeys $\max(\mathcal{C}^-/\mathcal{C}^+, \mathcal{C}^+/\mathcal{C}^-) \le \frac{\kappa + 2\sqrt{\kappa}}{2\sqrt{\kappa} + 1} < \sqrt{\kappa}$ with exact attainment by $G_\kappa$ on $(-\sqrt{\kappa}, 0, 1)$ (`bregman_three_cycle_sharp_bound`), and establishes the complete strictly increasing odd-cycle hierarchy $\rho_{2m+1}(\kappa) = \frac{\sqrt{\kappa}(m\sqrt{\kappa} + m + 1)}{(m + 1)\sqrt{\kappa} + m}$ converging via `Filter.Tendsto` to $\sqrt{\kappa}$ (`bregman_odd_cycle_hierarchy_and_limit`).
4. **Cubic Palindromic Quartic Law & Exp/KL Unboundedness (`M9`)**: Proves for $G_3(x) = x^3$ on $[0, \infty)$ that every ordered 3-cycle achieves at most $f(t_*) < 3/2 < 2$ at the exact palindromic quartic root $t_* \in (0, 1)$ solving $t^4 - 2t^3 + t^2 - 2t + 1 = 0$ ($t_* + t_*^{-1} = 1 + \sqrt{2}$, rational witness `7/5` at `(0, 1/2, 1)`), contrasted with rigorous `Tendsto ... atTop atTop` unboundedness for both $e^x$ and its Legendre dual KL kernel $y \ln y - y$ (`bregman_exp_and_kl_unbounded`).

---

## 2. Gate 1 — Mandatory Target Completion (`M1`–`M10` Item-by-Item Audit)

All `67 / 67` markdown `#L` anchors in `deep_dive_v4_26_2_bregman_cycle_asymmetry.md` were programmatically verified against `BregmanCycleAsymmetry.lean` with **`0` mismatches**.

| Item | Requirement | Verified Lean 4 Declarations & Exact Anchors | Status |
| :---: | :--- | :--- | :---: |
| **M1** | `bregmanDiv`, non-negativity, equivalence of $m$-strong convexity / $M$-smoothness with derivative slope pinching, two-sided quadratic sandwich | `bregmanDiv` (`L70`), `CurvaturePinched` (`L75`), `curvaturePinched_iff_strongConvex_and_smooth` (`L108`), `CurvaturePinched.continuous_deriv` (`L149`), `bregman_two_sided_quadratic_bounds` (`L181`) | **PASS** |
| **M2** | 6-line FTC linear-envelope proof of $1/\sqrt{\kappa} \le D_G(x\|y)/D_G(y\|x) \le \sqrt{\kappa}$ on $\mathbb{R}$ + unconditional `InnerProductSpace ℝ E` lift | `bregman_normalized_sqrt_kappa` (`L274`), `bregman_single_edge_sqrt_kappa_bound` (`L397`), `bregmanDivSpace` (`L496`), `bregman_innerProduct_sqrt_kappa_bound` (`L503`) | **PASS** |
| **M3** | Explicit $C^1$ piecewise-quadratic kernel $G_\kappa$ attaining exact equality at $(-\sqrt{\kappa}, 1)$ | `piecewiseQuadKernel` (`L577`), `hasDerivAt_piecewiseQuadKernel` (`L585`), `curvaturePinched_piecewiseQuadKernel` (`L631`), `piecewiseQuadKernel_sharpness` (`L647`) | **PASS** |
| **M4** | Exact Bregman–Shoelace signed-area identity for arbitrary `[NeZero n]` cycles | `cyclePlus` (`L679`), `cycleMinus` (`L683`), `shoelaceDoubleArea` (`L687`), `bregman_cycle_shoelace_identity` (`L725`) | **PASS** |
| **M5** | 2-cycle symmetry, exact $n = 3$ quadratic rigidity iff, strict 3-convex / 3-concave sign splitting | `bregman_two_cycle_symm` (`L744`), `bregman_three_cycle_diff_formula` (`L750`), `bregman_three_cycle_quadratic_rigidity` (`L765`), `bregman_three_cycle_sign_splitting` (`L820`) | **PASS** |
| **M6** | Exact Legendre orientation-reversal cycle duality + explicit `(exp, KL)` and `(x³, y^{3/2})` instances | `LegendrePair` (`L859`), `bregman_legendre_edge_duality` (`L867`), `bregman_legendre_cycle_duality` (`L879`), `legendrePair_exp_kl` (`L896`), `legendrePair_cubic_threeHalves` (`L912`) | **PASS** |
| **M7** | Sharp 3-cycle bound $(\kappa + 2\sqrt{\kappa})/(2\sqrt{\kappa} + 1) < \sqrt{\kappa}$ for arbitrary non-constant 3-cycles + exact attainment on $(-\sqrt{\kappa}, 0, 1)$ | `cycle_shift_invariant` (`L2300`), `three_cycle_reverse_swap` (`L2308`), `bregman_three_cycle_sharp_bound` (`L2328`) | **PASS** |
| **M8** | Cauchy–Schwarz odd-cycle hierarchy $\rho_{2m+1}(\kappa)$, strict monotonicity, exact attainment by $G_\kappa$, and `Tendsto ... atTop (𝓝 √κ)` | `oddCycleBound` (`L951`), `oddCycleWitness` (`L957`), `cycle_triangular_sums` (`L972`), `odd_cycle_quad_form_nonpos` (`L1111`), `bregman_odd_cycle_minus_le` (`L1211`), `bregman_odd_cycle_attainment` (`L1691`), `bregman_odd_cycle_hierarchy_and_limit` (`L2231`) | **PASS** |
| **M9** | Cubic palindromic quartic 3-cycle law (witness $7/5$, global max $t_*$, strict bound $< 3/2 < 2$) + `Tendsto ... atTop atTop` for `eˣ` and KL dual `y ln y - y` | `cubicKernel` (`L2439`), `cubicRatio` (`L2442`), `palindromicQuartic` (`L2446`), `cubicOptT` (`L2450`), `bregman_cubic_palindromic_quartic_law` (`L2466`), `bregman_exp_and_kl_unbounded` (`L2667`) | **PASS** |
| **M10** | Clean full build, axiom audit, 13-rule hygiene, live-verified bibliography, Standing Rule #4 mirror & README sync | `VerifyV4_26_2.lean` (`L1–L50`), `deep_dive_v4_26_2_bregman_cycle_asymmetry.md` (`L1–L167`), `workspace/deep_dives/deep_dive_26_2_bregman_cycle_asymmetry.md` (byte-identical) | **PASS** |

---

## 3. Gate 2 — Mathematical Correctness, Isolated Build, Axioms, Python & Live Citation Audit

### 3.1 Definitions, Quantifiers & Non-Vacuity Inspection
- **`M1`–`M2` (`L70–L512`)**: `bregman_innerProduct_sqrt_kappa_bound` quantifies over an arbitrary `[NormedAddCommGroup E] [InnerProductSpace ℝ E]` with Fréchet gradient `HasFDerivAt G (innerSL ℝ (gradG u)) u`, proving both lower and upper $\sqrt{\kappa}$ bounds with zero finite-dimensionality assumption.
- **`M4`–`M6` (`L725–L912`)**: `bregman_cycle_shoelace_identity` holds for every `[NeZero n]` and every `G : ℝ → ℝ`; `bregman_three_cycle_quadratic_rigidity` assumes only `Differentiable ℝ G`; `bregman_legendre_cycle_duality` transfers cleanly to concrete `(exp, KL)` and `(x³, 2(y/3)^{3/2})` pairs.
- **`M7`–`M9` (`L1211–L2673`)**: `bregman_three_cycle_sharp_bound` handles **all** non-constant 3-cycles `∃ i j : Fin 3, x i ≠ x j` without assuming monotonicity; `bregman_odd_cycle_hierarchy_and_limit` bundles universal upper bounds, exact attainment, strict monotonicity in `m`, strict `< √κ`, and `Tendsto ... atTop (𝓝 (Real.sqrt κ))`; `bregman_cubic_palindromic_quartic_law` proves the global upper bound across all `0 ≤ a ≤ b ≤ c` (`a < c`), exact palindromic root properties, and `7/5` witness.

### 3.2 Isolated Clean Build & Axiom Audit
An isolated clean copy of `mathlib_project` was built in a temporary directory with all `MathlibProject` artifacts excluded so `MathlibProject.V4.BregmanCycleAsymmetry` compiled from scratch:
- **Build Command**: `lake build MathlibProject.V4.BregmanCycleAsymmetry`
  - Result: **`BUILD_EXIT=0`** (`11.84s` wall time; `✔ [7129/7130] Built MathlibProject.V4.BregmanCycleAsymmetry (9.7s)`; `7,130` jobs; **`0` errors, `0` warnings**).
- **Axiom Audit Command**: `lake env lean VerifyV4_26_2.lean`
  - Result: **`VERIFY_EXIT=0`** (`4.34s`).
  - Coverage: **`29 / 29`** audited declarations across `M1–M9`.
  - Axiom Footprint: Every declaration depends strictly on `[propext, Classical.choice, Quot.sound]`; **`0`** `sorryAx`, **`0`** `Lean.ofReduceBool`, **`0`** custom axioms.
- **Static Hygiene & Standing Rule #4 Mirror**:
  - `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom `axiom`, `0` `opaque`, `0` `unsafe`, `0` `partial def`, `0` `maxHeartbeats`, `0` `maxRecDepth`, `0` `implemented_by`, `0` `extern`.
  - `0` dead definitions; `0` CJK characters; `0` local home-directory path leaks across Lean, Verify, Deep Dive, Mirror, and `mathlib_project/README.md`.
  - Standing Rule #4 mirror check: `deep_dive_v4_26_2_bregman_cycle_asymmetry.md` and `workspace/deep_dives/deep_dive_26_2_bregman_cycle_asymmetry.md` are **byte-identical** (`31,204` bytes).

### 3.3 Independent Python Verification (Every Formula & Prose Decimal)
An independent Python 3 stdlib script (`fractions.Fraction` + `math`) verified **every** numerical table entry and prose decimal approximation in `deep_dive_v4_26_2_bregman_cycle_asymmetry.md`:
1. **Odd-Cycle Table (`κ = 4, 9, 16`, `m = 1, 2, 3`)**: Confirmed exact rationals `(8/5, 7/4, 20/11)`, `(15/7, 27/11, 13/5)`, `(8/3, 22/7, 64/19)` and every 6-digit decimal (`1.818182`, `2.142857`, `2.454545`, `2.666667`, `3.142857`, `3.368421`).
2. **Cubic Palindromic Quartic**: Confirmed `t_* = 0.5310100565` and `f(t_*) = 1.4025059486` to all `10` quoted decimal places, plus `f(1/2) = 7/5`.
3. **Exponential 3-Cycle Divergence**: Confirmed exact $\mathcal{C}^- / \mathcal{C}^+$ on `(0, R - ln R, R)` equals `3.180273` at `R = 10` and `17.980180` at `R = 100` (all `6` digits exact!), strictly exceeding `(R - 2)/(2 √R)`.

### 3.4 Live Bibliographic Verification (`5 / 5` Exact Match with DOIs)
Every citation and DOI in Section 7 of `deep_dive_v4_26_2_bregman_cycle_asymmetry.md` was verified live via web search:
1. **H. H. Bauschke, J. Bolte, & M. Teboulle (2017)**, *Math. Oper. Res.* **42**(2), 330–348, DOI `10.1287/moor.2016.0817` — **VERIFIED EXACT**.
2. **L. M. Bregman (1967)**, *USSR Comput. Math. Math. Phys.* **7**(3), 200–217, DOI `10.1016/0041-5553(67)90040-7` — **VERIFIED EXACT**.
3. **R.-A. Dragomir, A. B. Taylor, A. d'Aspremont, & J. Bolte (2022)**, *Math. Program.* **194**(1), 41–83 (`arXiv:1911.08510`), DOI `10.1007/s10107-021-01618-1` — **VERIFIED EXACT**.
4. **M. Nilsson & P. Giselsson (2025/2026)**, *Optimization Letters* **20**(5), 917–953, DOI `10.1007/s11590-025-02266-6` — **VERIFIED EXACT**.
5. **R. T. Rockafellar (1970)**, *Convex Analysis*, Princeton Mathematical Series No. 28, Princeton University Press, DOI `10.1515/9781400873173` — **VERIFIED EXACT**.

---

## 4. Live 3-Dimensional Originality Audit

### 4.1 Verbatim Queries & Search Scope
- **Stage-1 & Stage-3 Live Web Searches**:
  1. `"Bregman" ("cycle" OR "cyclic" OR "odd cycle" OR "shoelace" OR "signed area" OR "asymmetry") divergence inequality`
  2. `"Bauschke" "Bolte" "Teboulle" 2017 "Mathematics of Operations Research" "symmetry" OR "relative smoothness" AND "Dragomir" "Taylor" "d'Aspremont" "Bolte" 2022 "Mathematical Programming"`
  3. `"The Symmetry Coefficient of Positively Homogeneous Functions" Nilsson Giselsson 2025 OR "symmetry coefficient" "Bauschke" "strongly convex" "smooth"`
  4. Live DOI verification of all 5 references (`10.1287/moor.2016.0817`, `10.1016/0041-5553(67)90040-7`, `10.1007/s10107-021-01618-1`, `10.1007/s11590-025-02266-6`, `10.1515/9781400873173`).
- **Local Mathlib4 Repository Check (`v4.37.0-rc1`)**: Zero Bregman divergence, Shoelace cycle asymmetry, or odd-cycle hierarchy files in Mathlib4.

### 4.2 Three-Dimensional Originality Verdict
1. **Statement Originality (High — Tier 1 Flagship)**: Proving the sharp universal $1/\sqrt{\kappa}$ single-edge asymmetry ceiling across all curvature-pinched kernels on arbitrary real inner product spaces (tightening the naive $1/\kappa$ sandwich), discovering the exact Bregman–Shoelace signed-area identity & $n = 3$ quadratic rigidity, establishing Legendre orientation-reversal cycle duality, and proving the exact strictly increasing Cauchy–Schwarz odd-cycle hierarchy $\rho_{2m+1}(\kappa) \uparrow \sqrt{\kappa}$ plus the cubic palindromic quartic law go cleanly beyond Bregman (1967), Rockafellar (1970), Bauschke–Bolte–Teboulle (2017), Dragomir et al. (2022), and Nilsson–Giselsson (2025/2026).
2. **Proof-Technique Originality (High)**: The 6-line FTC linear-envelope exact square `(r - 1)((r + 1)s - 1)² ≥ 0` + 1D slice lift to Hilbert spaces, and the bilinear triangular decomposition + monotone-weight threshold linearization + Cauchy–Schwarz reduction for all odd cycles `2m + 1`, are remarkably clean and conceptually self-contained.
3. **Formalization Originality (High — Fully Mathlib-Native)**: First Lean 4 / Mathlib4 formalization of Bregman divergence asymmetry, curvature-pinched `StrongConvexOn` equivalence, Hilbert-space slice lifts, Legendre cycle duality, and exact odd-cycle hierarchies (`2,774` LOC, `9.7s` compile time, `29/29` clean axioms).

---

## 5. Post-Acceptance Evaluation (Dimensions 3–5)

- **Dimension 3 — Mathematical Significance & Depth (`9.5 / 10`)**: Delivers an unexpectedly tight $\sqrt{\kappa}$ single-edge law and a closed-form odd-cycle ladder $\rho_{2m+1}(\kappa) \uparrow \sqrt{\kappa}$ linking real convex analysis (`26A51/26A24`), planar signed polygon area (`52A10`), Bregman optimization (`90C25`), and KL information geometry (`94A17`).
- **Dimension 4 — Structural Generalizability & Mathlib4 Engineering (`9.5 / 10`)**: Dimension-free `InnerProductSpace ℝ E` lift, arbitrary `[NeZero n]` cyclic indexing, exact `StrongConvexOn` equivalence, `Filter.Tendsto` asymptotics, zero `maxHeartbeats` overrides, and fast `9.7s` build.
- **Dimension 5 — Presentation, Precision & Attribution (`10 / 10`)**: Every single prose decimal (`6/6` and `10/10` digits), `67/67` `#L` anchors, and `5/5` DOI-verified references (including accurately correcting Nilsson's initial to `M. Nilsson`) match 100% verbatim.

---

## 6. Final Verdict

**ACCEPTED — PASS (Tier 1 Verified Flagship Original)**
- Ready for Coordinator Stage-4 cross-check and GitHub publication.
