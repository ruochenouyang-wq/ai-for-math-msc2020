# Deep Dive (v4.0): Left Leibniz Embedding-Tensor Feedback Control — Exact Orbit-Wise Linearization, Non-Lie Existence Window, and Quotient-Parameterized Kalman Switching (`17A32 → 93B52 / 93C55 / 93B05`)

> [!WARNING]
> **v5.1 Independent Audit Status & Errata Notice (`2026-12-23`) — Case `17-2` (`17A32 → 93B52/93C55/93B05`)**
> - **Current Audit Tier / Status**: **Tier 3 (Locked Conditional — Remediation Pending)** *(All tiers are conditional on formal and documentation remediation; legacy `v4.0` review reports and self-ratings have been retired and removed from this repository.)*
> - **Audit Summary & Known Errata**: **v5.1 errata**: Locked at **Tier 3** (`0` surviving Tier 1/2 anchors); exact orbit-wise linearization and fiber-trapped reductions (`M2–M5`) follow in 1–3 lines from **Kotov & Strobl (2020, *Comm. Math. Phys.* 376: 235–258)** embedding-tensor identity $\Theta(\Theta(x)y)=[\Theta(x),\Theta(y)]$; downstream control items (`M6–M9`) are elementary/known consequences; §5 `L105` previously mislabeled continuous-time weak orbit-freeze as `[Open-Problem]` (resolved on paper: weak orbit-freeze $\forall x, \Theta(\Theta(x)x)=0$ is already necessary and sufficient on every real Banach space; **not yet formalized in this repository**); formal correctness/prose remediation pending. **Prior art**: Blokh (1965), Loday–Pirashvili (1993), Kinyon–Weinstein (2001), Kotov–Strobl (2020), Markus (1960), Walcher (1991), Kálmán (1960). **Formalized scope**: Leibniz embedding-tensor linearization and finite-dimensional control illustrations.

- **Campaign Slot**: `P4-02` (Case `17-2`, Even Track — Phase 4 Wave 1)
- **Primary → Target MSC2020 Bridge**: `17A32` (Leibniz algebras) → `93B52` (Feedback control) / `93C55` (Discrete-time control systems) / `93B05` (Controllability)
- **Lean 4 / Mathlib4 Module**: `MathlibEven/V4/LeibnizFeedbackLinearization.lean` (`1,732` lines, `82` public `theorem`/`lemma` declarations + `35` definitions/structures, `0` dead definitions)
- **Standalone Axiom Audit**: `VerifyV4_17_2.lean` (`98` lines, `89 / 89` declarations audited: all `82` public theorems/lemmas plus `7` core constructive instances/isomorphisms; every declaration strictly $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$)
- **Toolchain**: `leanprover/lean4:v4.37.0-rc1` + offline Mathlib `v4.37.0-rc1`
- **Scope Summary** *(legacy v4.0 self-rating retired; see v5.1 notice above)*: establishing commutator-equivariant state-dependent feedback gains $\Theta : V \to_k \mathrm{End}_k(V)$ (`Θ (Θ x y) = [Θ x, Θ y]`) as an exact algebraic linearization mechanism for homogeneous quadratic discrete-time and continuous-time Markus control systems, proving the strictly non-Lie existence window, the fiber-trapped uncontrollability obstruction and affine LTI fiber reduction, a general two-stage quotient-switching fiber reachability theorem, a general Mathlib4 `LieModule` hemisemidirect product realization instantiated on 5D $\mathfrak{sl}_2(\mathbb{Q}) \ltimes V_2$ with explicit Borel-hyperplane Kalman rank switching, the exact symmetric-kernel characterization of weak orbit-freeze, and sharp 3D/2D bilinear boundaries.

---

## 1. Executive Summary & Core Mathematical Narrative

Consider a quadratic state-dependent feedback system on a module $V$ over a commutative ring $k$ (or a real Banach space $E$):
$$x_{t+1} = x_t + h\,\Theta(x_t)\,x_t \quad\text{(discrete time)}, \qquad \dot{x}(t) = \Theta(x(t))\,x(t) \quad\text{(continuous time)},$$
where $\Theta : V \to_k \mathrm{End}_k(V)$ is a $k$-linear map assigning to each state $x$ a linear feedback operator $\Theta(x) : V \to_k V$. In general, quadratic dynamics blow up double-exponentially and resist exact closed-form integration.

> **Central Question**: Which algebraic equivariance law on the state-dependent gain $\Theta : V \to_k \mathrm{End}_k(V)$ freezes the operator $\Theta(x_t) = \Theta(x_0)$ identically along every nonlinear trajectory—yielding exact orbit-wise linearization in both discrete and continuous time—and what controllability obstructions and switching laws emerge when additive control inputs are attached?

We prove in Lean 4 / Mathlib4 (zero `sorry`, zero `native_decide`) that **commutator equivariance** $\Theta(\Theta(x)\,y) = [\Theta(x), \Theta(y)]$ (the Kotov–Strobl embedding-tensor identity transposed into feedback control) yields a complete structural theory:

1. **Algebraic Core & Native Mathlib4 Quotient Lie Algebra (`M1`)**: Over **any** commutative ring $k$ (including characteristic $2$), commutator equivariance makes $(V, x \triangleright y := \Theta(x)\,y)$ a left Leibniz algebra with self-annihilation $\Theta(\Theta(x)\,x) = 0$ and two-sided Leibniz ideal $\mathrm{Leib}(V) := \mathrm{span}_k\{\Theta(x)\,x\} \subseteq \ker\Theta$. Without dividing by $2$, we construct native Mathlib4 `LieRing` and `LieAlgebra k (V ⧸ Θ.leibIdeal)` instances on the canonical quotient $V / \mathrm{Leib}(V)$ and prove that $\Theta$ factors as a genuine Mathlib4 Lie algebra representation `factorLieHom : (V ⧸ Θ.leibIdeal) →ₗ⁅k⁆ Module.End k V`.
2. **Unified Discrete & Continuous Exact Orbit Linearization (`M2`–`M3`)**:
   - In discrete time over any commutative ring $k$ (`M2`), every autonomous orbit satisfies $\Theta(x_t) = \Theta(x_0)$ and $x_t = (I + h\,\Theta(x_0))^t x_0$ for all $t \in \mathbb{N}$.
   - In continuous time over any real Banach space $E$ (and hence any finite-dimensional $\mathbb{R}^n$, `M3`), iterated power annihilation $\Theta((\Theta(x_0))^{n+1} x_0) = 0$ commutes $\Theta$ through Mathlib's `NormedSpace.exp` series, proving $\Theta(x(t)) = \Theta(x_0)$ and `HasDerivAt x (Θ (x t) (x t)) t` for $x(t) := \exp(t\,\Theta(x_0))\,x_0$ for all $t \in \mathbb{R}$.
3. **Strictly Non-Lie Existence Window (`M4`)**: Nontrivial autonomous quadratic drift $\exists x, \Theta(x)\,x \neq 0$ exists **if and only if** $\mathrm{Leib}(V) \neq \{0\}$; every classical Lie algebra ($\mathrm{Leib}(V) = \{0\}$) collapses both discrete and continuous autonomous flows to trivial frozen equilibria $x_t \equiv x_0$.
4. **Fiber-Trapped Controllability Obstruction & Affine LTI Reduction (`M5`)**: Under additive control $x_{t+1} = x_t + h\,\Theta(x_t)\,x_t + B u_t$ with $\mathrm{im}(B) \subseteq \ker\Theta$, arbitrary control sequences preserve $\Theta(x_t) = \Theta(x_0)$ and trap the trajectory in the affine coset $x_0 + \ker\Theta$, causing full-state uncontrollability whenever $\ker\Theta \subsetneq V$. Simultaneously, the fiber displacement $w_t := x_t - x_0$ obeys an exact affine LTI recursion and variation-of-constants formula parameterized solely by the frozen quotient class $\pi(x_0) \in V / \mathrm{Leib}(V)$.
5. **General Two-Stage Quotient-Switching Reachability (`M6`)**: Adding a quotient-steering channel $B_{\mathrm{q}} u^{\mathrm{q}}_t$ unlocks full switched-fiber reachability: if Stage 1 places $\pi(x_{t_1})$ in a quotient stratum where the $N$-step frozen fiber Kalman operator is surjective onto $\ker\Theta$, then Stage 2 turns off $u^{\mathrm{q}}$ and steers **every** target in $x_{t_1} + \ker\Theta$ in $N$ steps via exact LTI control while staying locked inside the switched fiber.
6. **General `LieModule` Hemisemidirect Product & 5D $\mathfrak{sl}_2(\mathbb{Q}) \ltimes V_2$ Kalman Switch (`M7`)**: For any Mathlib4 `LieAlgebra k g` and `LieModule k g M`, the hemisemidirect product `(X, v) ▷ (Y, w) = (⁅X, Y⁆, ⁅X, w⁆)` constructs a `LeibnizGain k (g × M)`. Instantiating $\mathfrak{sl}_2(\mathbb{Q}) \ltimes V_2$ (with an explicit Mathlib4 `LieEquiv` to `LieAlgebra.SpecialLinear.sl (Fin 2) ℚ`), we prove:
   - canonical quotient Lie isomorphism $(\mathfrak{sl}_2(\mathbb{Q}) \ltimes V_2)/\mathrm{Leib} \cong \mathfrak{sl}_2(\mathbb{Q})$,
   - exact Gaussian-spiral orbit $v_0(t) + i\,v_1(t) = (1 - i)^t$ for $X_{\mathrm{rot}} = (0, 1, -1)$,
   - exact hyperbolic Pell orbit $v_0(t)^2 - 2 v_1(t)^2 = (-1)^t$ (with $v_4 = (17, 12)$) for $X_{\mathrm{pell}} = (0, 2, 1)$,
   - exact fiber Kalman determinant $\det [b, (I + h\rho(X)) b] = h c$ switching fiber controllability rank $1 \leftrightarrow 2$ across the Borel hyperplane $c = 0$, and
   - an explicit 3-step two-stage reachability witness escaping $c = 0$ to reach any switched-fiber target $((0, 0, 1), w)$.
7. **Exact Symmetric-Kernel Characterization & Sharp Bilinear Boundaries (`M8`–`M9`)**:
   - Over any commutative ring with $2$ invertible (`IsUnit (2 : k)`), weak orbit-freeze ($\forall x, \Theta(\Theta(x)\,x) = 0$) is equivalent to symmetric-product annihilation $\forall x, y, \Theta(\Theta(x)\,y + \Theta(y)\,x) = 0$, which already suffices for discrete orbit-wise linearization yet is strictly weaker than full commutator equivariance (`M8`).
   - An explicit 3D gain on $\mathbb{Q}^3$ (`weakFreezeNotEquivGain`) satisfies weak orbit-freeze with nontrivial drift while violating commutator equivariance (`M9a`).
   - Perturbing a 2D equivariant gain (`baseGain2D`) in a single entry $\Theta(e_1)_{22} = 0 \to 1$ (`pertGain2D`) breaks orbit-freeze immediately at $t = 2$ ($25 \neq 13$) and forces exact quadratic recursion $y_{t+1} = (y_t + 1)^2$ with double-exponential blow-up $y_t + 1 \ge 2^{2^t}$ (`M9b`).

---

## 2. Beginner-Friendly Glossary & Mathlib4 Entry Points

Designed for a reader familiar with basic set theory and introductory Lean 4:

| Concept | Plain-Language Meaning | Literature Entry Point | Mathlib4 / Module Entry Point |
| :--- | :--- | :--- | :--- |
| **Linear Endomorphism & Commutator** | A linear map $A : V \to V$ is an endomorphism (`Module.End k V`); the commutator $[A, B] = A \circ B - B \circ A$ measures failure of order-independence. | Standard linear algebra | `Mathlib.Algebra.Lie.OfAssociative`: `Module.End`, `LieRing.ofAssociativeRing`, `⁅A, B⁆` |
| **Left Leibniz Algebra & Ideal $\mathrm{Leib}(V)$** | A bilinear product $x \triangleright y$ where left multiplication $L_x(y) = x \triangleright y$ acts as a derivation: $x \triangleright (y \triangleright z) = (x \triangleright y) \triangleright z + y \triangleright (x \triangleright z)$, without requiring $x \triangleright x = 0$. The span of all squares $x \triangleright x$ forms $\mathrm{Leib}(V)$; quotienting by it produces a genuine Lie algebra. | Blokh (1965), *Dokl. Akad. Nauk SSSR* **165**(3), 471–473; Loday & Pirashvili (1993), *Math. Ann.* **296**(1), 139–158 `[Cited-Verified]` | `Mathlib.Algebra.Lie.Basic`: `LieRing`, `LieAlgebra`; `Submodule.Quotient`; `LeibnizGain`, `leibIdeal`, `instQuotLieAlgebra` |
| **Embedding-Tensor / Commutator Equivariance** | A linear gain map $\Theta : V \to \mathrm{End}(V)$ satisfying $\Theta(\Theta(x)\,y) = [\Theta(x), \Theta(y)]$, turning state-dependent linear operators into a left Leibniz algebra. | Kotov & Strobl (2020), *Comm. Math. Phys.* **376**, 235–258 `[Cited-Verified]` | `IsCommutatorEquivariant`, `LeibnizGain.factorLieHom` |
| **Operator Exponential & Derivative** | For a bounded linear operator $A$ on a Banach space $E$, $\exp(t A) = \sum_{n=0}^{\infty} \frac{t^n}{n!} A^n$ satisfies $\frac{d}{dt}\exp(t A) = A \exp(t A)$. | Standard functional analysis & ODEs | `Mathlib.Analysis.SpecialFunctions.Exponential`: `NormedSpace.exp`, `NormedSpace.exp_eq_tsum`, `hasDerivAt_exp_smul_const'`; `HasDerivAt` |
| **Markus Quadratic ODE** | An autonomous homogeneous quadratic differential equation $\dot{x} = Q(x)$, studied via its associated non-associative algebra. | Markus (1960), *Contrib. Theory Nonlinear Oscillations* V, 185–212; Walcher (1991); Kinyon & Sagle (1995) `[Cited-Verified]` | `continuousOrbit`, `continuous_markus_ode_exact_linearization`, `continuous_markus_ode_fin` |
| **Fiber-Trapped Control & Kalman Operator** | A linear control system $w_{t+1} = A w_t + B u_t$ is controllable in $N$ steps if the Kalman reachability map $(u_0, \dots, u_{N-1}) \mapsto \sum_{j=0}^{N-1} A^{N-1-j} B u_j$ is surjective. | Kálmán (1960), *Proc. 1st IFAC Congress*, 481–493 `[Cited-Verified]` | `controlledOrbit`, `fiberKalmanOp`, `fiberKalmanMap`, `two_stage_quotient_switching_reachability` |
| **Hemisemidirect Product $\mathfrak{g} \ltimes M$** | Given a Lie algebra $\mathfrak{g}$ acting linearly on a module $M$, the product $(X, v) \triangleright (Y, w) = ([X, Y], X \cdot w)$ gives a canonical non-Lie left Leibniz algebra whenever $X \cdot w \not\equiv 0$. | Kinyon & Weinstein (2001), *Amer. J. Math.* **123**(3), 525–550 `[Cited-Verified]` | `Mathlib.Algebra.Lie.Basic` (`LieModule`); `Mathlib.Algebra.Lie.Classical` (`LieAlgebra.SpecialLinear.sl`); `hemisemidirectGain`, `SL2Q`, `sl2QEquivMathlib` |

---

## 3. Exact 1-to-1 Verification Map (`M1`–`M10`)

Every declaration below lives in `MathlibEven/V4/LeibnizFeedbackLinearization.lean` (`1,732` lines), compiles cleanly under `lake build MathlibEven` (`6,973` jobs, `0` errors, `0` warnings), and is axiom-audited in `VerifyV4_17_2.lean` (`89 / 89` audited declarations strictly $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$).

| Req | Lean 4 Declarations (`LeibnizFeedbackLinearization.*`) | Exact Line Ranges | Verified Result | Provenance |
| :---: | :--- | :---: | :--- | :---: |
| **M1** | `left_leibniz_identity`, `self_annihilation`, `leibIdeal_le_ker`, `leibIdeal_right_ideal`, `LeibnizGain.instQuotLieRing`, `LeibnizGain.instQuotLieAlgebra`, `LeibnizGain.factorLieHom` | `L116–L124`, `L127–L130`, `L149–L157`, `L177–L192`, `L252–L281`, `L298–L307` | Over any `CommRing k` (including char `2`): commutator equivariance induces a left Leibniz algebra with $\Theta(\Theta(x)\,x) = 0$, two-sided ideal $\mathrm{Leib}(V) \le \ker\Theta$, native Mathlib4 `LieAlgebra k (V ⧸ Θ.leibIdeal)`, and factored Lie representation `factorLieHom : (V ⧸ Θ.leibIdeal) →ₗ⁅k⁆ Module.End k V`. | `[Lean-Verified]` |
| **M2** | `discrete_exact_orbit_linearization` | `L371–L387` | Over any `CommRing k`: autonomous orbit $x_{t+1} = x_t + h\Theta(x_t)x_t$ satisfies $\forall t, \Theta(x_t) = \Theta(x_0)$ and exact orbit-wise linearization $x_t = (1 + h\Theta(x_0))^t x_0$. | `[Lean-Verified]` |
| **M3** | `continuousOrbit_gain_invariant`, `continuous_markus_ode_exact_linearization`, `continuous_markus_ode_fin` | `L431–L455`, `L456–L477`, `L492–L510` | Over any real Banach space $E$ (and `Fin n → ℝ`): $x(t) := \exp(t\Theta(x_0))\,x_0$ satisfies $x(0) = x_0$, $\Theta(x(t)) = \Theta(x_0)$, and `HasDerivAt x (Θ (x t) (x t)) t` for all $t \in \mathbb{R}$. | `[Lean-Verified]` |
| **M4** | `autonomous_drift_nontrivial_iff`, `lie_case_discrete_frozen`, `lie_case_continuous_frozen`, `strictly_nonLie_existence_window` | `L511–L527`, `L528–L542`, `L543–L570`, `L571–L586` | $(\exists x, \Theta(x)\,x \neq 0) \iff \mathrm{Leib}(V) \neq \bot$; Lie algebras ($\mathrm{Leib}(V) = \bot$) freeze both discrete and continuous autonomous orbits at $x_0$. | `[Lean-Verified]` |
| **M5** | `fiber_trapped_gain_invariant`, `fiber_trapped_coset_invariant`, `fiber_trapped_uncontrollable`, `fiber_affine_lti_recursion`, `fiber_variation_of_constants`, `fiber_trapped_obstruction_and_lti_reduction` | `L609–L649`, `L660–L742` | When $\mathrm{im}(B) \le \ker\Theta$: gain invariance $\Theta(x_t) = \Theta(x_0)$, coset trapping $x_t - x_0 \in \ker\Theta$, full-state uncontrollability for $\ker\Theta \neq \top$, exact affine LTI recursion, and variation-of-constants expansion parameterized solely by $\pi(x_0) \in V / \mathrm{Leib}(V)$. | `[Lean-Verified]` |
| **M6** | `two_stage_quotient_switching_reachability` | `L848–L933` | General two-stage reachability: steering $\pi(x_{t_1})$ into a quotient stratum with surjective $N$-step `fiberKalmanMap` allows Stage 2 ($u^{\mathrm{q}}_t = 0$ for $t \ge t_1$) to reach every target in $x_{t_1} + \ker\Theta$ at time $t_1 + N$ while remaining locked in the switched fiber. | `[Lean-Verified]` |
| **M7** | `hemisemidirectGain`, `hemisemidirectQuotientLieEquiv`, `sl2QEquivMathlib`, `sl2Gain_leibIdeal_eq_ker_fst`, `sl2QuotientLieEquiv_comp_mathlib`, `sl2_gaussian_spiral_orbit`, `sl2_hyperbolic_pell_orbit`, `sl2_fiber_kalman_det`, `sl2_kalman_rank_switch_iff`, `sl2_two_stage_reachability_witness` | `L934–L953`, `L985–L1002`, `L1147–L1177`, `L1208–L1234`, `L1261–L1266`, `L1282–L1377`, `L1402–L1408`, `L1433–L1530` | General `LieModule` hemisemidirect product $\mathfrak{g} \ltimes M$ & concrete 5D $\mathfrak{sl}_2(\mathbb{Q}) \ltimes V_2$ (`≃ₗ⁅ℚ⁆` Mathlib `sl (Fin 2) ℚ`): quotient isomorphism, exact Gaussian spiral $(1-i)^t$, exact Pell orbit $v_0^2 - 2v_1^2 = (-1)^t$ ($v_4 = (17, 12)$), exact Kalman $\det = hc$, rank switch $1 \leftrightarrow 2$ iff $c \neq 0$, and explicit 3-step two-stage reachability from $c = 0$. | `[Lean-Verified]` |
| **M8** | `weak_orbit_freeze_iff_symmetric_kernel` (+ `discreteOrbit_exact_linearization_of_weak_freeze`) | `L1542–L1571` (`L357–L370`) | Over any `CommRing k` with `IsUnit (2 : k)`: $(\forall x, \Theta(\Theta(x)\,x) = 0) \iff (\forall x, y, \Theta(\Theta(x)\,y + \Theta(y)\,x) = 0)$; weak orbit-freeze already implies exact discrete orbit-wise linearization. | `[Lean-Verified]` |
| **M9** | `counterexample_3D_weak_freeze_not_equivariant`, `counterexample_2D_perturbation_blowup` | `L1588–L1607`, `L1676–L1728` | Sharp bilinear boundaries: 3D $\mathbb{Q}^3$ weak-freeze non-equivariant counterexample with nontrivial drift (`M9a`), and 2D $\mathbb{Q}^2$ single-entry perturbation $\Theta(e_1)_{22} = 1$ causing immediate divergence at $t = 2$ ($25 \neq 13$), exact $y_{t+1} = (y_t + 1)^2$, and $y_t + 1 \ge 2^{2^t}$ (`M9b`). | `[Lean-Verified]` |
| **M10** | `VerifyV4_17_2.lean` & full build/hygiene compliance | `VerifyV4_17_2.lean` (`L1–L98`) | `lake build MathlibEven` (`0` errors, `0` warnings, `0` `maxHeartbeats`), `89/89` audited axioms clean, `0` dead defs, `0` forbidden tokens, `0` CJK, `0` path leaks, `README.md` synced. | `[Lean-Verified]` |

---

## 4. Mandatory Prior-Art Attribution & Strict Stripped-Domain Cuts (`[Cited-Verified]`)

1. **Leibniz Algebras & Canonical Lie Quotient (`17A32`)**:
   - **A. Blokh (1965)**, *"A generalization of the concept of a Lie algebra"* (*O obobshchenii ponyatiya algebry Li*), *Doklady Akademii Nauk SSSR* **165**(3), 471–473 `[Cited-Verified]`.
   - **J.-L. Loday & T. Pirashvili (1993)**, *"Universal enveloping algebras of Leibniz algebras and (co)homology"*, *Mathematische Annalen* **296**(1), 139–158 `[Cited-Verified]`.
   - **M. K. Kinyon & A. Weinstein (2001)**, *"Leibniz algebras, Courant algebroids, and multiplications on reductive homogeneous spaces"*, *American Journal of Mathematics* **123**(3), 525–550 `[Cited-Verified]`.
   - **Strict Cut**: The left Leibniz identity, the inclusion $\mathrm{Leib}(V) \subseteq \mathrm{Ann}_L(V)$, the canonical Lie quotient $V/\mathrm{Leib}(V)$, and the hemisemidirect product $\mathfrak{g} \ltimes M$ are classical algebraic constructions explicitly credited to Blokh, Loday–Pirashvili, and Kinyon–Weinstein. We formalize them natively in Mathlib4 (including characteristic $2$ and Mathlib `LieAlgebra`/`LieModule` interoperability) as the algebraic engine for our control-theoretic theorems `M2`–`M9`.
2. **Embedding Tensors & Higher Gauge Theory**:
   - **A. Kotov & T. Strobl (2020)**, *"The embedding tensor, Leibniz–Loday algebras, and their higher gauge theories"*, *Communications in Mathematical Physics* **376**, 235–258 (`arXiv:1812.08611`) `[Cited-Verified]`.
   - **Strict Cut**: Kotov & Strobl analyze the embedding tensor $\Theta : V \to \mathfrak{g}$ satisfying $\Theta(\Theta(x)\,y) = [\Theta(x), \Theta(y)]$ in gauged supergravity and $L_\infty$ tensor hierarchies, not in discrete/continuous feedback control, controllability obstructions, or Kalman rank switching.
3. **Markus Algebras & Homogeneous Quadratic ODEs**:
   - **L. Markus (1960)**, *"Quadratic differential equations and non-associative algebras"*, in *Contributions to the Theory of Nonlinear Oscillations*, Vol. V (L. Cesari, J. LaSalle, & S. Lefschetz, eds.), Princeton University Press, pp. 185–212 `[Cited-Verified]`.
   - **S. Walcher (1991)**, *Algebras and Differential Equations*, Hadronic Press, Palm Harbor, FL `[Cited-Verified]`.
   - **M. K. Kinyon & A. A. Sagle (1995)**, *"Quadratic dynamical systems and algebras"*, *Journal of Differential Equations* **117**(1), 67–126, DOI `10.1006/jdeq.1995.1049` `[Cited-Verified]`.
   - **Strict Cut**: Markus, Walcher, and Kinyon–Sagle associate commutative non-associative algebras to homogeneous quadratic ODEs $\dot{x} = Q(x)$ and study phase portraits, idempotents, and derivations. None of these works (nor state-dependent Riccati equation / geometric control theory) establish left Leibniz embedding-tensor orbit-wise exact linearization in unified discrete/continuous form (`M2`–`M3`), the strictly non-Lie existence window (`M4`), fiber-trapped controllability obstructions (`M5`), general two-stage quotient-switching fiber reachability (`M6`), or quotient-parameterized Kalman rank switching (`M7`).
4. **Linear State-Space Controllability (`93B05`)**:
   - **R. E. Kálmán (1960)**, *"On the general theory of control systems"*, *Proceedings of the First International Congress of IFAC* (Moscow, 1960), Butterworths, London, pp. 481–493 `[Cited-Verified]`.
   - **Strict Cut**: Classical LTI controllability is credited to Kálmán; our contribution shows how Leibniz embedding-tensor feedback decomposes a nonlinear quadratic control system into quotient-parameterized frozen LTI fibers whose Kalman rank switches discontinuously across algebraic hypersurfaces (e.g., the Borel hyperplane $c = 0$ in $\mathfrak{sl}_2 \ltimes V_2$).

---

## 5. Explicit Non-Claims & Open Frontier

- **Continuous-Time Weak Orbit-Freeze vs. Full Equivariance (`[Not Formalized in This Repository — Resolved on Paper]`)**: *(v5.1 Erratum: Previously mislabeled `[Open-Problem]`. Audit analysis shows weak orbit-freeze $\forall x, \Theta(\Theta(x)\,x) = 0$ is already necessary and sufficient on every real Banach space $E$; **not yet formalized in this repository**.)* In this module, `M3` assumes iterated power annihilation $\Theta((\Theta(x_0))^{n+1} x_0) = 0$.
- **Global Time-Optimal / Minimum-Energy Quotient Switching**: Theorem `M6` proves exact finite-time reachability via a clean two-stage switching protocol without claiming optimality with respect to quadratic control cost or minimum horizon $t_1 + N$.

---

## 6. Verification & Build Audit

- **Full Library Build**: `lake build MathlibEven` — **PASS** (`6,973` jobs, `0` errors, `0` warnings, `0` `maxHeartbeats`).
- **Axiom Audit**: `lake env lean VerifyV4_17_2.lean` — **PASS** (`89 / 89` declarations strictly $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$; zero `sorryAx`, zero `Lean.ofReduceBool`).
- **Static Hygiene**: `0` `sorry` / `admit` / `native_decide` / custom `axiom` / `unsafe` / `partial def`; `0` dead definitions; `0` CJK characters; `0` local home-directory path leaks.

---

## 7. Originality Input Packet (For Stage-3 Independent Review)

- **Core Hypotheses**: A linear state-dependent feedback gain $\Theta : V \to_k \mathrm{End}_k(V)$ over a commutative ring $k$ (or continuous linear $\Theta : E \to_L (E \to_L E)$ over a real Banach space $E$) satisfying commutator equivariance $\Theta(\Theta(x)\,y) = [\Theta(x), \Theta(y)]$, coupled with additive fiber/quotient control channels $B, B_{\mathrm{q}}, B_{\mathrm{f}}$ where $\mathrm{im}(B_{\mathrm{f}}) \le \ker\Theta$.
- **Principal Conclusions**:
  1. Native characteristic-free Mathlib4 Lie quotient $V/\mathrm{Leib}(V)$ and factored Lie representation (`M1`).
  2. Exact orbit-wise linearization in both discrete time $x_t = (I + h\Theta(x_0))^t x_0$ (`M2`) and continuous Banach-space time $x(t) = \exp(t\Theta(x_0))\,x_0$ with `HasDerivAt` (`M3`).
  3. Exact strictly non-Lie existence window $(\exists x, \Theta(x)\,x \neq 0) \iff \mathrm{Leib}(V) \neq \bot$ (`M4`).
  4. Fiber-trapped uncontrollability obstruction and quotient-parameterized affine LTI reduction + variation-of-constants formula (`M5`).
  5. General two-stage quotient-switching fiber reachability theorem (`M6`) and concrete 5D $\mathfrak{sl}_2(\mathbb{Q}) \ltimes V_2$ realization with Gaussian spiral, hyperbolic Pell invariant, exact Kalman determinant $hc$, Borel rank switch, and 3-step switching reachability witness (`M7`).
  6. Exact symmetric-kernel equivalence for weak orbit-freeze (`M8`) plus sharp 3D non-equivariant weak-freeze and 2D double-exponential blow-up boundaries (`M9`).
- **Core Proof Ideas & Key Lemmas**:
  - Polarization identity $\Theta(a)\,b + \Theta(b)\,a = \Theta(a+b)(a+b) - \Theta(a)\,a - \Theta(b)\,b$ proves $\mathrm{Leib}(V)$ is a right ideal in all characteristics (including char $2$) without dividing by $2$ (`symm_prod_mem_leibIdeal`, `leibIdeal_right_ideal`).
  - Inductively annihilating all powers $\Theta((\Theta(x_0))^{n+1} x_0) = 0$ (`ContinuousLeibnizGain.iter_pow_annihilation`) lets `ContinuousLinearMap.map_tsum` collapse the entire `NormedSpace.exp` series to its $n = 0$ term, after which `hasDerivAt_exp_smul_const'` directly yields the nonlinear Markus ODE `HasDerivAt`.
  - Showing $\ker\Theta$ is a right ideal (`ker_right_ideal`) implies invariance under $(1 + h\Theta(x_1))^m$ (`ker_invariant_quotientTransitionOp_pow`) and ensures the autonomous displacement $((1 + h\Theta(x_1))^N - 1) x_1$ lies in $\ker\Theta$ (`autonomous_displacement_mem_ker`), making Stage-2 LTI inversion exact inside $\ker\Theta$.
- **Self-Checked Mathlib4 Overlap Notes**: Mathlib4 (`v4.37.0-rc1`) has `LieAlgebra`, `LieModule`, `LieAlgebra.SpecialLinear.sl`, and `NormedSpace.exp` (`hasDerivAt_exp_smul_const'`), which we reuse directly; Mathlib4 has **no** Leibniz algebra library, **no** embedding-tensor feedback linearization theorems, **no** hemisemidirect Leibniz construction, and **no** quotient-switching Kalman reachability formalization.
