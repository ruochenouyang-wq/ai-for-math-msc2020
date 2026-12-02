# Independent Stage-3 Review (v4.0): Case `P4-02 (17-2)` — Left Leibniz Embedding-Tensor Feedback Control, Exact Orbit-Wise Linearization, and Quotient-Parameterized Kalman Switching

- **Case ID**: `P4-02 (17-2)` — `LeibnizFeedbackLinearization.lean`
- **Track & R&D Window**: Even Track — R&D Window #2 (`mathlib_project_rd2/`)
- **MSC2020 Cross-Domain Route**: `17A32` (Leibniz algebras) $\longrightarrow$ `93B52` (Feedback control) / `93C55` (Discrete-time control systems) / `93B05` (Controllability)
- **Reviewed Artifacts**:
  - `mathlib_project_rd2/MathlibEven/V4/LeibnizFeedbackLinearization.lean` (`1,732` lines, `105` top-level declarations including `82` public `theorem`/`lemma` declarations + `35` active definitions/structures, `0` dead defs)
  - `mathlib_project_rd2/VerifyV4_17_2.lean` (`98` lines, `89/89` declarations audited via `#print axioms`: all `82` public theorems/lemmas + `7` constructive instances/equivalences)
  - `mathlib_project_rd2/deep_dives_v4/deep_dive_v4_17_2_leibniz_feedback_linearization.md` (`127` lines, 100% English, post-patch re-verified)
- **Stage-3 Verdict**: **PASS — Tier 1 Verified Flagship Original** *(passed after 1-line Gate-2 bibliographic patch correcting Kálmán 1960 IFAC Congress year `Moscow, 1959 → Moscow, 1960`)*

---

## 1. Executive Decision Summary

Case `P4-02 (17-2)` passes every v4.0 Stage-3 gate cleanly and earns **Tier 1 Verified Flagship Original**:

1. **Genuine Cross-Domain Synergy (`17A32 × 93B52 / 93C55 / 93B05`)**: While Blokh (1965), Loday & Pirashvili (1993), and Kinyon & Weinstein (2001) developed the algebraic theory of Leibniz algebras, Kotov & Strobl (2020) analyzed embedding tensors in gauged supergravity / higher gauge theory, and Markus (1960), Walcher (1991), and Kinyon & Sagle (1995) studied homogeneous quadratic ODEs via commutative Markus algebras, none of these bodies of work (nor nonlinear control / SDRE / geometric control theory) established commutator-equivariant Leibniz feedback gains as a unified discrete-and-continuous exact orbit-wise linearization mechanism with fiber-trapped uncontrollability, two-stage quotient-switching reachability, and quotient-parameterized Kalman rank switching.
2. **Deep Native Mathlib4 Execution (`M1`–`M10`)**:
   - Builds native `LieRing` and `LieAlgebra k (V ⧸ Θ.leibIdeal)` instances over arbitrary commutative rings $k$ (**including characteristic $2$**, without dividing by $2$) and factors $\Theta$ as a genuine Mathlib Lie homomorphism `factorLieHom : (V ⧸ Θ.leibIdeal) →ₗ⁅k⁆ Module.End k V`;
   - Unifies discrete-time linearization $x_t = (1 + h\Theta(x_0))^t x_0$ (`M2`) with continuous-time Banach-space Markus ODE linearization $x(t) = \mathrm{NormedSpace.exp}\,(t\cdot\Theta(x_0))\,x_0$ satisfying `HasDerivAt` (`M3`);
   - Proves the strictly non-Lie existence window (`M4`), fiber-trapped controllability obstruction & affine LTI variation-of-constants reduction (`M5`), a general two-stage quotient-switching fiber reachability theorem (`M6`), a general `LieModule` hemisemidirect product instantiated on 5D $\mathfrak{sl}_2(\mathbb{Q}) \ltimes V_2$ bridged via `sl2QEquivMathlib : SL2Q ≃ₗ⁅ℚ⁆ sl (Fin 2) ℚ` (`M7`), the exact symmetric-kernel characterization of weak orbit-freeze for `IsUnit (2 : k)` (`M8`), and sharp 3D non-equivariant weak-freeze & 2D double-exponential blow-up boundaries (`M9`).

---

## 2. Gate 1 — Item-by-Item Pre-Coding Checklist Audit (`M1`–`M10`)

All `10 / 10` pre-coding checklist items are **Complete**, with `36 / 36` declaration-and-line anchors in `deep_dive_v4_17_2_leibniz_feedback_linearization.md` verified exact (`0` mismatches):

| Item | Requirement | Lean 4 Declarations & Verified Anchors | Deep Dive Section | Status |
| :---: | :--- | :--- | :---: | :---: |
| **M1** | Commutator equivariance, left Leibniz identity, self-annihilation (`Leib(V) ≤ ker Θ`, all chars incl. char 2), native Mathlib4 `LieAlgebra k (V ⧸ Θ.leibIdeal)` & `factorLieHom` | `left_leibniz_identity` (`L116`), `self_annihilation` (`L127`), `leibIdeal_le_ker` (`L149`), `leibIdeal_right_ideal` (`L177`), `LeibnizGain.instQuotLieRing` (`L252`), `LeibnizGain.instQuotLieAlgebra` (`L277`), `LeibnizGain.factorLieHom` (`L298`) | §1, §3 | **Complete** |
| **M2** | Discrete-time exact autonomous orbit-wise linearization $x_t = (1 + h\Theta(x_0))^t x_0$ over any `CommRing k` | `discrete_exact_orbit_linearization` (`L371–L387`) | §1, §3 | **Complete** |
| **M3** | Continuous-time Markus quadratic ODE exact linearization via `NormedSpace.exp` & `HasDerivAt` over Banach spaces `E` and `Fin n → ℝ` | `continuousOrbit_gain_invariant` (`L431`), `continuous_markus_ode_exact_linearization` (`L456`), `continuous_markus_ode_fin` (`L492`) | §1, §3 | **Complete** |
| **M4** | Strictly non-Lie existence window $(\exists x, \Theta(x)x \ne 0) \iff \mathrm{Leib}(V) \ne \bot$ + discrete & continuous Lie collapse | `autonomous_drift_nontrivial_iff` (`L511`), `lie_case_discrete_frozen` (`L528`), `lie_case_continuous_frozen` (`L543`), `strictly_nonLie_existence_window` (`L571`) | §1, §3 | **Complete** |
| **M5** | Fiber-trapped controllability obstruction ($\mathrm{im}(B) \le \ker\Theta$), affine LTI fiber recursion & variation-of-constants parameterized by $\pi(x_0) \in V / \mathrm{Leib}(V)$ | `fiber_trapped_gain_invariant` (`L609`), `fiber_trapped_coset_invariant` (`L623`), `fiber_trapped_uncontrollable` (`L632`), `fiber_affine_lti_recursion` (`L660`), `fiber_variation_of_constants` (`L675`), `fiber_trapped_obstruction_and_lti_reduction` (`L713`) | §1, §3 | **Complete** |
| **M6** | General two-stage quotient-switching fiber reachability theorem | `two_stage_quotient_switching_reachability` (`L848–L933`) | §1, §3 | **Complete** |
| **M7** | General `LieModule` hemisemidirect product $\mathfrak{g} \ltimes M$ & concrete 5D $\mathfrak{sl}_2(\mathbb{Q}) \ltimes V_2$ (`sl2QEquivMathlib`, Gaussian spiral, Pell orbit $v_0^2 - 2 v_1^2 = (-1)^t$, Kalman $\det = hc$, Borel switch, 3-step witness) | `hemisemidirectGain` (`L934`), `hemisemidirectQuotientLieEquiv` (`L985`), `sl2QEquivMathlib` (`L1147`), `sl2Gain_leibIdeal_eq_ker_fst` (`L1208`), `sl2_gaussian_spiral_orbit` (`L1282`), `sl2_hyperbolic_pell_orbit` (`L1313`), `sl2_fiber_kalman_det` (`L1402`), `sl2_kalman_rank_switch_iff` (`L1433`), `sl2_two_stage_reachability_witness` (`L1485`) | §1, §3 | **Complete** |
| **M8** | Exact symmetric-kernel characterization of weak orbit-freeze for `IsUnit (2 : k)` | `weak_orbit_freeze_iff_symmetric_kernel` (`L1542–L1571`) | §1, §3 | **Complete** |
| **M9** | 3D weak-freeze non-equivariant counterexample & 2D perturbation divergence ($25 \ne 13$, $y_{t+1} = (y_t+1)^2$, $y_t+1 \ge 2^{2^t}$) | `counterexample_3D_weak_freeze_not_equivariant` (`L1588–L1607`), `counterexample_2D_perturbation_blowup` (`L1676–L1728`) | §1, §3 | **Complete** |
| **M10** | v4.0 hygiene, build, `89/89` axiom audit, live-verified bibliography & README sync | `VerifyV4_17_2.lean` (`L1–L98`) | §3, §4, §6 | **Complete** |

---

## 3. Gate 2 — Mathematical, Computational, Build & Bibliographic Audit

### 3.1 Isolated Clean Build & Exhaustive Axiom Audit
An isolated clean build directory was constructed under `/tmp` (linking only `.lake/packages`), compiling `MathlibEven.V4.LeibnizFeedbackLinearization` from scratch and running `lake env lean VerifyV4_17_2.lean`:

- **Isolated Clean Build**: **`BUILD_EXIT=0`** in **`5.07s`** (`5,458` jobs, **`0` errors**, **`0` warnings**, **`0` `maxHeartbeats`**).
- **Standalone Axiom Audit (`VerifyV4_17_2.lean`)**: **`VERIFY_EXIT=0`** in **`3.36s`** — **`89 / 89`** declarations (all `82` public theorems/lemmas plus `7` constructive instances/isomorphisms) depend strictly on **`[propext, Classical.choice, Quot.sound]`** (`0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` custom axioms).

### 3.2 Static Hygiene Audit
- **`LeibnizFeedbackLinearization.lean`** (`1,732` lines, `82,902` bytes): `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom `axiom`, `0` `unsafe`, `0` `partial `, `0` `implemented_by`, `0` `@[extern`, `0` `maxHeartbeats`, `0` `maxRecDepth`, `0` dead defs, `0` CJK characters, `0` local home-directory path leaks.
- **`VerifyV4_17_2.lean`** (`98` lines) & **`deep_dive_v4_17_2_leibniz_feedback_linearization.md`** (`127` lines): `0` forbidden tokens, `0` CJK, `0` local home-directory path leaks, `36 / 36` exact line anchors.

### 3.3 Definitions, Quantifiers & Independent Python Verification
Direct inspection of `LeibnizGain.instQuotLieRing` (`L252`), `continuous_markus_ode_exact_linearization` (`L456`), `two_stage_quotient_switching_reachability` (`L848`), `sl2_kalman_rank_switch_iff` (`L1433`), `sl2_two_stage_reachability_witness` (`L1485`), `weak_orbit_freeze_iff_symmetric_kernel` (`L1542`), and `counterexample_2D_perturbation_blowup` (`L1676`) confirms non-vacuous universal quantification and rigorous Mathlib4 integration.

Independent Python verification reproduced all concrete orbits and boundaries:
- **Gaussian spiral** ($X_{\mathrm{rot}} = E - F$, $I + X_{\mathrm{rot}} = \begin{pmatrix}1&1\\-1&1\end{pmatrix}$): `[(1,0), (1,-1), (0,-2), (-2,-2), (-4,0), (-4,4)]`.
- **Hyperbolic Pell orbit** ($X_{\mathrm{pell}} = 2E + F$, $I + X_{\mathrm{pell}} = \begin{pmatrix}1&2\\1&1\end{pmatrix}$): `[(1,0), (1,1), (3,2), (7,5), (17,12), (41,29)]`, satisfying $v_0^2 - 2 v_1^2 = (-1)^t$ identically (`[1, -1, 1, -1, 1, -1]`).
- **2D blow-up perturbation**: linearized `[1, 4, 13, 40, 121]` vs. nonlinear `[1, 4, 25, 676, 458329]`, diverging immediately at $t = 2$ ($25 \ne 13$).

### 3.4 Live Bibliographic Verification & Gate-2 Patch Closure (`8 / 8` Verified)
All 8 citations in §4 were live-verified:
- **A. Blokh (1965)**, *Dokl. Akad. Nauk SSSR* **165**(3), 471–473 — **Verified**.
- **J.-L. Loday & T. Pirashvili (1993)**, *Math. Ann.* **296**(1), 139–158 — **Verified**.
- **M. K. Kinyon & A. Weinstein (2001)**, *Amer. J. Math.* **123**(3), 525–550 — **Verified**.
- **A. Kotov & T. Strobl (2020)**, *Comm. Math. Phys.* **376**, 235–258 (`arXiv:1812.08611`) — **Verified**.
- **L. Markus (1960)**, in *Contrib. Theory Nonlinear Oscillations*, Vol. V (L. Cesari, J. LaSalle, & S. Lefschetz, eds.), Princeton Univ. Press, pp. 185–212 — **Verified** (editors completed in Gate-2 patch).
- **S. Walcher (1991)**, *Algebras and Differential Equations*, Hadronic Press — **Verified**.
- **M. K. Kinyon & A. A. Sagle (1995)**, *J. Differential Equations* **117**(1), 67–126, DOI `10.1006/jdeq.1995.1049` — **Verified**.
- **R. E. Kálmán (1960)**, *Proc. First International Congress of IFAC* (Moscow, 1960), Butterworths, London, pp. 481–493 — **Gate-2 Patch Applied & Verified** (`Moscow, 1959 → Moscow, 1960`, `1959` count = `0`).

---

## 4. Live 3-Dimensional Originality Audit

### 4.1 Verbatim Search Queries & Scope
- **Scope**: Live scholarly web search across Leibniz algebras, embedding tensors, Markus/Walcher quadratic ODEs, nonlinear/SDRE/geometric control, and local Mathlib4 (`v4.37.0-rc1`).
- **Verbatim Queries**:
  1. `"Leibniz algebra" ("quadratic differential equation" OR "quadratic ODE" OR "Markus" OR "Walcher" OR "Kinyon" OR "dynamical system" OR "linearization")`
  2. `"Leibniz algebra" ("control" OR "feedback" OR "controllability" OR "Kalman" OR "discrete-time" OR "SDRE")`
  3. `"quadratic" "x_{t+1}" OR "x(t) = exp" "Leibniz algebra" OR "left-symmetric" OR "embedding tensor" "linearization"`
  4. `"The Embedding Tensor, Leibniz-Loday Algebras, and Their Higher Gauge Theories" Kotov Strobl 2020 "Communications in Mathematical Physics" 376 235 258 AND "Universal enveloping algebras of Leibniz algebras" Loday Pirashvili 1993 296 139 158`
  5. `"Quadratic differential equations and non-associative algebras" Markus 1960 AND "Algebras and Differential Equations" Walcher 1991 "Hadronic" OR "publisher"`
  6. `"Quadratic dynamical systems and algebras" Kinyon Sagle 1995 AND "Leibniz algebras, Courant algebroids, and multiplications on reductive homogeneous spaces" Kinyon Weinstein 2001`

### 4.2 Closest Prior Literature & Three-Dimensional Verdict
- **Statement Originality (Tier 1 — Flagship Original)**: First formulation of commutator-equivariant Leibniz feedback control with unified discrete/continuous exact orbit-wise linearization, strictly non-Lie existence window, fiber-trapped uncontrollability & affine LTI reduction, general two-stage quotient-switching reachability, concrete $\mathfrak{sl}_2 \ltimes V_2$ Borel-hyperplane Kalman rank switch, and symmetric-kernel weak-freeze characterization. Classical algebraic ingredients (Blokh 1965, Loday–Pirashvili 1993, Kinyon–Weinstein 2001, Kotov–Strobl 2020) are transparently credited and strictly separated.
- **Proof Originality (Tier 1 — Flagship Original)**: Characteristic-free polarization proof of `leibIdeal_right_ideal` (without dividing by $2$), iterated-power annihilation collapsing `NormedSpace.exp` via `ContinuousLinearMap.map_tsum` into `hasDerivAt_exp_smul_const'`, and general right-ideal invariance driving two-stage quotient-switching LTI inversion.
- **Formalization Originality (High — First in Lean 4 / Mathlib4)**: Mathlib4 has zero Leibniz-algebra modules (`Analysis/Real/Pi/Leibniz.lean` only); this module introduces characteristic-free Leibniz quotients natively as Mathlib `LieAlgebra`, hemisemidirect products from Mathlib `LieModule`, an explicit `LieEquiv` to `LieAlgebra.SpecialLinear.sl (Fin 2) ℚ`, and Banach-space `NormedSpace.exp` Markus ODE linearization.

---

## 5. Post-Acceptance Evaluation (Dimensions 3, 4, 5)

- **Dimension 3 — Mathematical Significance & Cross-Domain Depth (`4.9 / 5`)**: Cleanly unites non-associative Leibniz algebra (`17A32`), infinite-dimensional Banach-space ODEs, and discrete/continuous controllability theory (`93B52`/`93B05`) with sharp algebraic and dynamical boundaries.
- **Dimension 4 — Formalization Engineering & Mathlib Integration (`5.0 / 5`)**: `1,732` LOC compiling in `5.07s` with `0` warnings, `89/89` clean standard axioms, `0` dead defs, and seamless interoperability with Mathlib's `LieAlgebra`, `LieModule`, `SpecialLinear.sl`, `NormedSpace.exp`, and `HasDerivAt`.
- **Dimension 5 — Reproducibility, Hygiene & Exposition (`5.0 / 5`)**: Beginner-accessible glossary, exact `36/36` anchor table, transparent non-claims, and all `8/8` references live-verified post-patch.

---

## 6. Final Verdict

**PASS — Tier 1 Verified Flagship Original** (`P4-02 / 17-2` accepted following 1-line Gate-2 citation patch; Phase 4 tally: **`1 / 2` Wave 1 accepted**).
