# Deep Dive (`P4-08 / 41-2`): Chebyshev Koopman Equivariance and Iterated Polynomial Best-Approximation Corollaries

> [!WARNING]
> **v5.1 Independent Audit Status & Errata Notice (`2026-12-23`) — Case `41-2` (`41A10/41A50 → 37E05/47B33`)**
> - **Current Audit Tier / Status**: **Tier 3 (Locked Conditional — Remediation Pending)** *(All tiers are conditional on formal and documentation remediation; legacy `v4.0` review reports and self-ratings have been retired and removed from this repository.)*
> - **Audit Summary & Known Errata**: **v5.1 errata**: Locked at **Tier 3** (`0` surviving Tier 1/2 anchors); polynomial iteration & non-autonomous error formulas (`M5–M8`) follow directly from classical Chebyshev $E_{d-1}(P)=|\mathrm{lc}(P)|/2^{d-1}$ + $\mathrm{lc}(P\circ Q)=\mathrm{lc}(P)\mathrm{lc}(Q)^d$, and `M2–M4` follow from cyclic-shift symmetry averaging (Cheney 1966; Rivlin 1990; Adler–Rivlin 1964); missing prior art includes Chebyshev (1854/1859), Ostrovskii–Pakovitch–Zaidenberg (1996), Meinardus (1967), Singer (1970), Geronimo–Van Assche (1988), and Brolin (1965); correctness remediation pending. **Prior art**: Chebyshev (1854), Ulam–von Neumann (1947), Adler–Rivlin (1964), Cheney (1966), Rivlin (1990), Peherstorfer (2001), Totik (2001). **Formalized scope**: Chebyshev Koopman equivariance and $0$-$1$ approximation dichotomy.

- **Campaign ID**: `P4-08` (Route `41-2`)
- **MSC2020 Bridge**: `41A10` / `41A50` (Approximation by polynomials; Best approximation, Chebyshev systems) $\longrightarrow$ `37E05` / `47B33` (Dynamical systems involving maps of the interval; Composition / Koopman operators)
- **Lean 4 Module**: `MathlibEven/V4/ChebyshevKoopmanEquivariance.lean` (`1,688` LOC, `module` + `public import` + `@[expose] public section`)
- **Axiom Audit Script**: `VerifyV4_41_2.lean` (`80 / 80` public declarations audited: `71` public theorems/lemmas + `9` public definitions/instances; strictly $\subseteq$ `{propext, Classical.choice, Quot.sound}`)
- **Toolchain**: `leanprover/lean4:v4.37.0-rc1` + Mathlib4 `v4.37.0-rc1`
- **Tier**: Tier 3 (Locked Conditional — Remediation Pending) (see v5.1 Audit Notice above)

---

## Executive Summary & Closest-Known-Theorem Disclosure

Classical polynomial approximation theory studies how well a continuous function $f \in C([-1, 1])$ can be approximated by polynomials of degree at most $n$, quantified by the uniform error $E_n(f)$ and the weighted $L^p$ error $E_n^{(p)}(f)$ (Cheney 1966; Rivlin 1990).

This module provides a Mathlib4-native formalization (v5.1 audit status: Tier 3 (Locked Conditional — Remediation Pending)) of two families of elementary identities connecting polynomial best approximation to interval composition:

1. **Cyclic-Shift Symmetry-Averaging Generalization (`M2`–`M4`, universal)**: For every $m \ge 1$, $n \in \mathbb{N}$, $0 \le r < m$, and continuous $f : [-1, 1] \to \mathbb{R}$,
   $$E_{mn + r}(f \circ T_m) = E_n(f), \qquad E_{mn + r}^{(p)}(f \circ T_m) = E_n^{(p)}(f) \quad (1 \le p < \infty),$$
   where $\mu_{\mathrm{Cheb}}$ is the pushforward Chebyshev probability measure on $[-1, 1]$ and $E_n^{(p)}$ is built natively on Mathlib4's `MeasureTheory.eLpNorm` (`chebyshev_koopman_plateau_Linf`, `chebyshev_koopman_plateau_Lp`). Mathematically, this is a **5-line cyclic-shift symmetry-averaging generalization** ($\theta \mapsto \theta + 2\pi k/m$) of the classical textbook $m = 2$ even-function best-approximation theorem (Cheney 1966; Rivlin 1990).
2. **Leading-Coefficient Composition Corollaries (`M5`–`M8`)**: Combining Chebyshev's classical top-degree formula $E_{d-1}(P) = |\mathrm{lc}(P)| / 2^{d-1}$ (Rivlin 1990; formalized in `bestApprox_top_eq_leadingCoeff`) with the elementary identity $\mathrm{lc}(P \circ Q) = \mathrm{lc}(P)\mathrm{lc}(Q)^d$ yields—in **2–4 algebraic lines**—the non-autonomous and iterated factorization identities (for $k \ge 1$, $m_i \ge 1$, $d = \deg P \ge 1$, and $m = \deg Q \ge 2$):
   $$E_{\prod_i m_i - 1}(Q_{k-1} \circ \cdots \circ Q_0) = \prod_{i=0}^{k-1} \bigl(E_{m_i - 1}(Q_i)\bigr)^{\prod_{j > i} m_j}, \qquad E_{d m^k - 1}(P \circ Q^{[k]}) = E_{d - 1}(P) \cdot \bigl(E_{m - 1}(Q)\bigr)^{d(m^k - 1)/(m - 1)},$$
   the four-way `List.TFAE` equivalence characterizing $Q = \pm T_m$ (`M7`, `chebyshev_dynamical_zero_one_dichotomy`), and concrete specializations on the logistic family $L_\mu(x) = 1 - \mu x^2$ (`M8`, `logistic_zero_one_transition`, $0 < \mu \le 2$), the cubic $x^3$ (`cubic_surjective_collapse`), and $E_5(x^3 \circ (1 - \frac{3}{2} x^2)) = 27 / 256$ (`nonautonomous_logistic_cubic_witness`).

---

## 1. Mathematical Motivation & Beginner Glossary

### Intuitive Overview

Suppose $f$ is a continuous function on $[-1, 1]$. How much "harder" is it to approximate the dynamically folded function $f \circ Q$ than $f$ itself, when $Q : [-1, 1] \to [-1, 1]$ is a polynomial of degree $m$?

In one direction, there is a completely general upper bound: if $p$ approximates $f$ to accuracy $\varepsilon$ with degree $n$, then $p \circ Q$ approximates $f \circ Q$ to accuracy at most $\varepsilon$ with degree at most $mn$, giving $E_{mn}(f \circ Q) \le E_n(f)$.

In the reverse direction, something remarkable happens precisely for the Chebyshev polynomials $T_m(\cos \theta) = \cos(m \theta)$. Because $\theta \mapsto \theta + 2\pi k / m$ acts transitively on the $m$ preimages of $T_m(\cos \theta)$, averaging any degree-$(mn + r)$ polynomial $q$ ($0 \le r < m$) over this cyclic fiber projects $q$ onto an exact composition $p \circ T_m$ with $\deg(p) \le n$. By the triangle inequality (for $L^\infty$) or discrete Jensen's inequality combined with translation invariance of Haar measure on $\mathbb{R} / 2\pi \mathbb{Z}$ (for $L^p(\mu_{\mathrm{Cheb}})$), this projection is a contraction! Consequently, the intermediate degrees $mn, mn + 1, \dots, mn + m - 1$ buy **zero** improvement in approximation error — creating an exact flat plateau of length $m$.

Now flip the perspective to a polynomial self-map $Q$ of degree $m \ge 2$ itself. Intuitively, under $k$-fold iteration $Q^{[k]}$ ($k \ge 1$), its degree grows exponentially to $m^k$ while its leading coefficient obeys $\mathrm{lc}(Q^{[k]}) = \mathrm{lc}(Q)^{(m^k - 1)/(m - 1)}$ (leading to `bestApprox_iterated_self_exact`). Since Chebyshev's classical extremal theorem pins down the exact top-degree error $E_{d - 1}(P) = |\mathrm{lc}(P)| / 2^{d - 1}$, the ratio $|\mathrm{lc}(Q)| / 2^{m - 1} = E_{m - 1}(Q)$ becomes an exact multiplicative cocycle under composition. Every polynomial self-map of $[-1, 1]$ satisfies $E_{m - 1}(Q) \le 1$, with equality **if and only if** $Q = \pm T_m$. Thus iterating $Q$ amplifies even the tiniest sub-Chebyshev leading-coefficient defect into a doubly-exponential collapse to $0$, leaving $\pm T_m$ as the unique persistent rigid points at error level $1$.

### Beginner Glossary & Mathlib4 Entry Points

| Concept | Mathematical Definition | Lean 4 / Mathlib4 Entry Point |
| :--- | :--- | :--- |
| Chebyshev polynomial $T_m$ | Polynomial satisfying $T_m(\cos \theta) = \cos(m \theta)$ | `Polynomial.Chebyshev.T`, `T_real_cos`, `T_mul`, `natDegree_T`, `leadingCoeff_T` |
| Chebyshev extremal bound | $\deg P \le d$ and $\|P\| \le 1$ on $[-1,1] \implies [x^d]P \le 2^{d-1}$, equality iff $P = T_d$ | `Polynomial.Chebyshev.coeff_le_of_forall_abs_le_one`, `coeff_eq_iff_of_forall_abs_le_one` |
| Uniform norm on $[-1, 1]$ | $\|f\|_\infty = \sup_{x \in [-1, 1]} |f(x)|$ | `supNormIcc` (`sSup ((fun x => |f x|) '' Set.Icc (-1) 1)`) |
| Best uniform approximation error | $E_n(f) = \inf_{\deg p \le n} \|f - p\|_\infty$ | `bestApprox` (`sInf {c \| ∃ p, p.natDegree ≤ n ∧ c = supNormIcc (f - p)}`) |
| Chebyshev equilibrium measure $\mu_{\mathrm{Cheb}}$ | Pushforward of $\frac{1}{\pi} d\theta|_{[0,\pi]}$ along $\cos$; Bochner integral equals $\frac{1}{\pi}\int g\,d\nu_T$ on continuous $g$ | `muCheb`, `isProbabilityMeasure_muCheb`, `Polynomial.Chebyshev.measureT`, `integral_muCheb_eq_inv_pi_mul_measureT` |
| Weighted $L^p(\mu_{\mathrm{Cheb}})$ norm | $\|g\|_{L^p(\mu_{\mathrm{Cheb}})} = \bigl(\int |g|^p \, d\mu_{\mathrm{Cheb}}\bigr)^{1/p}$ | `lpNormCheb` built directly via `MeasureTheory.eLpNorm g (ENNReal.ofReal p) muCheb` |
| Best $L^p(\mu_{\mathrm{Cheb}})$ approximation error | $E_n^{(p)}(f) = \inf_{\deg p \le n} \|f - p\|_{L^p(\mu_{\mathrm{Cheb}})}$ | `bestApproxLp` |
| Polynomial iteration | $Q^{[0]} = X$, $Q^{[k+1]} = Q \circ Q^{[k]}$ | `polyIter` (`polyIter_T : polyIter (T ℝ m) k = T ℝ (m ^ k)`) |
| Non-autonomous composition | $Q_{k-1} \circ \cdots \circ Q_0$ for a list `[Q_0, ..., Q_{k-1}]` | `nonautonomousComp` |
| Logistic interval family | $L_\mu(x) = 1 - \mu x^2$ on $[-1, 1]$ for $0 < \mu \le 2$ | `logisticPoly` (`logisticPoly_two_eq_neg_T2 : logisticPoly 2 = -T ℝ 2`) |
| 4-way logical equivalence | Equivalence of a list of propositions | `List.TFAE` |
| Asymptotic convergence to $0$ | $\lim_{k \to \infty} E_{m^k - 1}(Q^{[k]}) = 0$ (exact doubly-exponential rate given by `nonChebyshev_doubly_exponential_collapse`) | `Filter.Tendsto ... Filter.atTop (nhds 0)` |

---

## 2. Proof Architecture

```mermaid
flowchart TD
    M1["M1: Self-Map Monotonicity\n(bestApprox_comp_le, bestApprox_comp_iter_le)"]
    M2["M2: Dihedral Averaging Projection\n(dihedralAvg_cos -> dihedralAvg_T_real_cos -> dihedralAvg_poly_eq_comp_T)"]
    M3["M3: L-infty Koopman Plateau\n(chebyshev_koopman_plateau_Linf, transfer_iff)"]
    M4["M4: Genuine eLpNorm L^p(mu_Cheb) Plateau\n(muCheb, lpNormCheb_comp_T, chebyshev_koopman_plateau_Lp)"]
    M5["M5: Exact Top-Error & Uniqueness\n(bestApprox_top_eq_leadingCoeff, bestApprox_top_unique)"]
    M6["M6: Non-Autonomous & Iterated Factorization\n(bestApprox_top_comp, _nonautonomous_comp_fin, _iterated_poly_exact)"]
    M7["M7: Chebyshev 0-1 Rigidity Dichotomy\n(bestApprox_selfMap_le_one_and_eq_iff, List.TFAE, collapse)"]
    M8["M8: Phase-Transition & Surjective Witnesses\n(logistic_zero_one_transition, cubic_surjective_collapse, 27/256)"]

    M1 --> M3
    M2 --> M3
    M2 --> M4
    M5 --> M6
    M5 --> M7
    M6 --> M7
    M7 --> M8
    M6 --> M8
```

### Key Technical Highlights

- **Exact trigonometric root-of-unity cancellation without ad-hoc Fourier libraries**: `dihedralAvg_cos` uses Euler's formula $\cos \alpha = \operatorname{Re}(e^{i\alpha})$ and `geom_sum_eq` in $\mathbb{C}$ to prove the exact orthogonal projection identity $\frac{1}{m}\sum_{k=0}^{m-1} \cos(j(\theta + 2\pi k/m)) = \mathbf{1}_{m \mid j} \cos(j\theta)$. Expanding any polynomial $q \in \mathcal{P}_{mn + r}$ in the Chebyshev basis via strong induction on degree (`chebyshev_span_poly_le`) lifts this directly to `dihedralAvg_poly_eq_comp_T`.
- **Genuine Mathlib4 `MeasureTheory.eLpNorm` bridge**: Rather than defining a toy integral surrogate, `muCheb` is constructed as the pushforward probability measure `((ENNReal.ofReal Real.pi⁻¹) • volume.restrict (Set.Icc 0 Real.pi)).map Real.cos`, whose Bochner integral on continuous functions on $[-1, 1]$ is proved equal to $\pi^{-1}$ times the Bochner integral against Mathlib's `Polynomial.Chebyshev.measureT` (`integral_muCheb_eq_inv_pi_mul_measureT`), and plugged directly into `MeasureTheory.eLpNorm`. The `L^p` plateau lower bound combines `ConvexOn.map_sum_le` on $t \mapsto |t|^p$ ($p \ge 1$) with `Function.Periodic.intervalIntegral_add_eq` on $[0, 2\pi]$ (`integral_two_pi_cos_shift`).
- **Exact cocycle algebra for top-degree errors**: Using Mathlib's `Polynomial.Chebyshev.coeff_le_of_forall_abs_le_one` and `coeff_eq_iff_of_forall_abs_le_one`, we derive both $E_{d - 1}(P) = |\mathrm{lc}(P)| / 2^{d - 1}$ and the exact uniqueness of the best approximant $q = P - (\mathrm{lc}(P)/2^{d-1}) T_d$. Combining this with `Polynomial.leadingCoeff_comp` yields the exact multiplicative exponent law `(m_2 - 1) + (m_1 - 1) m_2 = m_1 m_2 - 1`, from which the non-autonomous product formula, the autonomous geometric-series exponent $(m^k - 1)/(m - 1)$, and the 4-way `List.TFAE` rigidity dichotomy follow cleanly.

---

## 3. Exact `M1`–`M10` Verification Anchor Table

All line numbers below refer to `MathlibEven/V4/ChebyshevKoopmanEquivariance.lean` (total `1,688` lines).

| Checklist Item | Requirement | Lean 4 Declaration Anchor(s) | Exact Line(s) |
| :--- | :--- | :--- | :--- |
| **`M1`** | Self-map best-approximation monotonicity (single & iterated) | `bestApprox_comp_le`, `bestApprox_comp_iter_le` | `L309`, `L330` |
| **`M2`** | Dihedral / cyclic trigonometric averaging projection | `dihedralAvg_cos`, `dihedralAvg_T_real_cos`, `chebyshev_span_poly_le`, `dihedralAvg_poly_eq_comp_T` | `L341`, `L417`, `L435`, `L480` |
| **`M3`** | Chebyshev Koopman $L^\infty$ Plateau Theorem + iterated + transfer | `chebyshev_koopman_plateau_Linf`, `chebyshev_koopman_plateau_Linf_iter`, `chebyshev_bestApprox_transfer_iff` | `L550`, `L611`, `L620` |
| **`M4`** | Genuine `MeasureTheory.eLpNorm` $L^p(\mu_{\mathrm{Cheb}})$ Plateau Theorem | `muCheb`, `isProbabilityMeasure_muCheb`, `integral_muCheb_eq_inv_pi_mul_measureT`, `integral_muCheb_comp_T`, `lpNormCheb`, `lpNormCheb_comp_T`, `bestApproxLp`, `chebyshev_koopman_plateau_Lp`, `chebyshev_koopman_plateau_Lp_iter` | `L641`, `L644`, `L682`, `L723`, `L767`, `L796`, `L807`, `L835`, `L1001` |
| **`M5`** | Exact top-error leading-coefficient formula & uniqueness | `bestApprox_top_eq_leadingCoeff`, `bestApprox_top_eq_leadingCoeff_zpow`, `bestApprox_top_unique` | `L1025`, `L1101`, `L1111` |
| **`M6`** | Exact non-autonomous & iterated dynamical factorization | `bestApprox_top_comp`, `nonautonomousComp`, `bestApprox_nonautonomous_comp`, `bestApprox_nonautonomous_comp_fin`, `bestApprox_iterated_self_exact`, `bestApprox_iterated_poly_exact` | `L1184`, `L1207`, `L1214`, `L1257`, `L1351`, `L1376` |
| **`M7`** | Chebyshev Dynamical $0$-$1$ Rigidity Dichotomy (4-way `List.TFAE` + collapse) | `bestApprox_selfMap_le_one_and_eq_iff`, `chebyshev_dynamical_zero_one_dichotomy`, `nonChebyshev_doubly_exponential_collapse` | `L1399`, `L1446`, `L1504` |
| **`M8`** | Parametric transition, surjective collapse & non-autonomous witnesses | `logisticPoly`, `logisticPoly_two_eq_neg_T2`, `logistic_zero_one_transition`, `cubic_surjective_collapse`, `nonautonomous_logistic_cubic_witness` | `L1524`, `L1551`, `L1559`, `L1605`, `L1667` |
| **`M9`** | Zero-sorry build + 100% axiom audit (`VerifyV4_41_2.lean`) | `VerifyV4_41_2.lean` (`80 / 80` public declarations strictly $\subseteq$ `{propext, Classical.choice, Quot.sound}`) | `VerifyV4_41_2.lean` |
| **`M10`** | English deep-dive + verified references + v5.1 claim/overlap disclosures | This document (`deep_dives_v4/deep_dive_v4_41_2_chebyshev_koopman_equivariance.md`) + `README.md` | Sections 1–6 |

---

## 4. Detailed Walkthrough of Formalized Results

### 4.1 Uniform Norm, Best Approximation, and Self-Map Monotonicity (`M1`)

- The uniform norm on $[-1, 1]$ is defined as `supNormIcc` (`supNormIcc`, L65), equipped with boundedness (`bddAbove_abs_image_Icc`, L68), nonnegativity (`supNormIcc_nonneg`, L81), universal upper-bound characterization (`supNormIcc_le_iff`, L85), definiteness (`supNormIcc_eq_zero_iff`, L94), scaling (`supNormIcc_smul`, L106), contraction under interval self-maps (`supNormIcc_comp_le`, L127), and exact isometry under surjective self-maps (`supNormIcc_comp_eq_of_surj`, L136).
- Chebyshev polynomials map $[-1, 1]$ onto $[-1, 1]$ (`T_real_mapsTo_Icc`, L160; `T_real_surjOn_Icc`, L164) with exact unit norm $\|T_m\|_\infty = 1$ (`supNormIcc_T_eval`, L150).
- The degree-$n$ best uniform approximation error is `bestApprox` (`bestApprox`, L176), proved nonnegative (`bestApprox_nonneg`, L189), antitone in $n$ (`bestApprox_antitone`, L210), invariant under sign flip (`bestApprox_comp_neg`, L217), and characterized by `bestApprox_le` (`bestApprox_le`, L195) and `le_bestApprox_iff` (`le_bestApprox_iff`, L200).
- Polynomial iteration is defined by `polyIter` (`polyIter`, L254), with pointwise evaluation (`eval_polyIter`, L263), invariance of $[-1, 1]$ (`polyIter_mapsTo_Icc`, L270), exact degree multiplication (`natDegree_polyIter`, L291), and the Chebyshev semigroup law $T_m^{[k]} = T_{m^k}$ (`polyIter_T`, L298).
- **Monotonicity (`M1`)**: For any polynomial self-map $Q$ of $[-1, 1]$ with $\deg Q \le m$, composing approximants yields `E_{m * n}(f ∘ Q) ≤ E_n(f)` (`bestApprox_comp_le`, L309), and by induction `E_{m^k * n}(f ∘ Q^[k]) ≤ E_n(f)` (`bestApprox_comp_iter_le`, L330).

### 4.2 Dihedral / Cyclic Averaging Projection (`M2`)

- `dihedralAvg_cos` (`dihedralAvg_cos`, L341) proves the exact root-of-unity projection identity on cosines: for every $m \ge 1$, $j \in \mathbb{N}$, and $\theta \in \mathbb{R}$,
  $$\frac{1}{m} \sum_{k=0}^{m-1} \cos\!\left(j\left(\theta + \frac{2\pi k}{m}\right)\right) = \begin{cases} \cos(j \theta), & m \mid j, \\ 0, & m \nmid j. \end{cases}$$
- Combining this with `T_real_cos` and `T_mul` yields `dihedralAvg_T_real_cos` (`dihedralAvg_T_real_cos`, L417): the cyclic average of $T_j(\cos(\theta + 2\pi k / m))$ equals $T_{j/m}(T_m(\cos \theta))$ when $m \mid j$ and $0$ otherwise.
- Every polynomial $q \in \mathbb{R}[X]$ of degree $\le N$ lies in the linear span of $\{T_0, \dots, T_N\}$ (`chebyshev_span_poly_le`, L435). Applying linearity of averaging gives the exact polynomial projection theorem (`dihedralAvg_poly_eq_comp_T`, L480): if $\deg q \le mn + r$ with $r < m$, then there exists $p \in \mathbb{R}[X]$ of degree $\le n$ such that
  $$\frac{1}{m} \sum_{k=0}^{m-1} q\!\left(\cos\!\left(\theta + \frac{2\pi k}{m}\right)\right) = p(T_m(\cos \theta)) \quad \forall \theta \in \mathbb{R}.$$

### 4.3 Chebyshev Koopman $L^\infty$ Plateau & Best-Approximant Transfer (`M3`)

- **Main $L^\infty$ Plateau Theorem (`chebyshev_koopman_plateau_Linf`, L550)**: For all $m \ge 1$, $n \in \mathbb{N}$, $r < m$, and $f \in C([-1, 1])$,
  $$E_{mn + r}(f \circ T_m) = E_n(f).$$
  The upper bound follows from `bestApprox_antitone` and `bestApprox_comp_le`. For the lower bound, any candidate $q \in \mathcal{P}_{mn + r}$ is projected via `dihedralAvg_poly_eq_comp_T` to $p \in \mathcal{P}_n$, and at every $x = \cos(m\varphi) \in [-1, 1]$ the triangle inequality on the $m$ preimages gives $|f(x) - p(x)| \le \|f \circ T_m - q\|_\infty$.
- **Iterated $L^\infty$ Plateau (`chebyshev_koopman_plateau_Linf_iter`, L611)**: Applying `polyIter_T` gives $E_{m^k n + r'}(f \circ T_m^{[k]}) = E_n(f)$ for all $r' < m^k$.
- **Best-Approximant Transfer (`chebyshev_bestApprox_transfer_iff`, L620)**: For every polynomial $p \in \mathbb{R}[X]$, $\|f - p\|_\infty = E_n(f) \iff \|f \circ T_m - p \circ T_m\|_\infty = E_{mn + r}(f \circ T_m)$ (in particular, when $\deg p \le n$, $p \circ T_m \in \mathcal{P}_{mn + r}$).

### 4.4 Genuine `MeasureTheory.eLpNorm` $L^p(\mu_{\mathrm{Cheb}})$ Plateau Theorem (`M4`)

- The normalized Chebyshev equilibrium probability measure is defined natively as the pushforward measure `muCheb` (`muCheb`, L641) with `IsProbabilityMeasure` instance (`isProbabilityMeasure_muCheb`, L644) and total mass `muCheb Set.univ = 1` (`muCheb_univ`, L652).
- Integration against `muCheb` reduces to $\frac{1}{\pi}\int_0^\pi g(\cos \theta)\, d\theta$ (`integral_muCheb_eq_integral_cos`, L672), agrees identically with $\pi^{-1}$ times Mathlib's `Polynomial.Chebyshev.measureT` (`integral_muCheb_eq_inv_pi_mul_measureT`, L682), and folds cleanly to the $2\pi$-periodic average $\frac{1}{2\pi}\int_0^{2\pi} g(\cos \theta)\, d\theta$ (`integral_muCheb_eq_integral_two_pi`, L688).
- Using $2\pi$-periodicity of $\theta \mapsto g(\cos \theta)$ (`integral_two_pi_cos_shift`, L712) and the substitution $u = m\theta$, we prove exact measure-theoretic invariance $\int g(T_m(x))\, d\mu_{\mathrm{Cheb}} = \int g(x)\, d\mu_{\mathrm{Cheb}}$ (`integral_muCheb_comp_T`, L723).
- The weighted $L^p$ norm is defined directly on Mathlib's `MeasureTheory.eLpNorm` as `lpNormCheb` (`lpNormCheb`, L767), proved equal to $(\int |g|^p \, d\mu_{\mathrm{Cheb}})^{1/p}$ (`lpNormCheb_eq_integral_rpow`, L772) and invariant under the Chebyshev Koopman operator (`lpNormCheb_comp_T`, L796).
- With `bestApproxLp` (`bestApproxLp`, L807), the **$L^p(\mu_{\mathrm{Cheb}})$ Plateau Theorem (`chebyshev_koopman_plateau_Lp`, L835)** proves
  $$E_{mn + r}^{(p)}(f \circ T_m) = E_n^{(p)}(f) \quad \forall 1 \le p < \infty,\; m \ge 1,\; r < m.$$
  Its lower bound combines `dihedralAvg_poly_eq_comp_T`, convexity of $t \mapsto |t|^p$ (`ConvexOn.map_sum_le`), monotonicity of interval integrals, and shift invariance (`integral_two_pi_cos_shift`). The iterated version is `chebyshev_koopman_plateau_Lp_iter` (`chebyshev_koopman_plateau_Lp_iter`, L1001).

### 4.5 Exact Top-Error Leading-Coefficient Formula & Uniqueness (`M5`)

- **Top-Error Formula (`bestApprox_top_eq_leadingCoeff`, L1025)**: For every real polynomial $P$ of degree $d \ge 1$,
  $$E_{d - 1}(P) = \frac{|\mathrm{lc}(P)|}{2^{d - 1}}$$
  (with equivalent integer-exponent form `bestApprox_top_eq_leadingCoeff_zpow`, L1101). The upper bound exhibits the Chebyshev truncation $q = P - (\mathrm{lc}(P)/2^{d-1}) T_d$, while the lower bound applies Mathlib's `Polynomial.Chebyshev.coeff_le_of_forall_abs_le_one` to $\pm \|P - q\|_\infty^{-1} (P - q)$.
- **Exact Uniqueness (`bestApprox_top_unique`, L1111)**: A polynomial $q$ of degree $\le d - 1$ attains $\|P - q\|_\infty = E_{d - 1}(P)$ if and only if $q = P - (\mathrm{lc}(P)/2^{d-1}) T_d$, proved via Mathlib's `Polynomial.Chebyshev.coeff_eq_iff_of_forall_abs_le_one`.

### 4.6 Exact Non-Autonomous & Iterated Dynamical Factorization (`M6`)

- **Two-Step Composition Cocycle (`bestApprox_top_comp`, L1184)**: For $\deg Q_1 = m_1 \ge 1$ and $\deg Q_2 = m_2 \ge 1$,
  $$E_{m_1 m_2 - 1}(Q_2 \circ Q_1) = E_{m_2 - 1}(Q_2) \cdot \bigl(E_{m_1 - 1}(Q_1)\bigr)^{m_2}.$$
- **Non-Autonomous Dynamical Factorization**: Defining `nonautonomousComp` (`nonautonomousComp`, L1207), we prove both the recursive list factorization (`bestApprox_nonautonomous_comp`, L1214) and the closed-form `Fin (k + 1)` product formula (`bestApprox_nonautonomous_comp_fin`, L1257):
  $$E_{\prod_i m_i - 1}(Q_k \circ \cdots \circ Q_0) = \prod_{i=0}^{k} \bigl(E_{m_i - 1}(Q_i)\bigr)^{\prod_{j > i} m_j}.$$
- **Exact Autonomous Iterated Formulas**: Using the exact integer divisibility `(m - 1) ∣ (m ^ k - 1)` (`sub_one_dvd_pow_sub_one`, L1330) and recurrence `geom_exp_succ` (`geom_exp_succ`, L1334), we prove
  $$E_{m^k - 1}(Q^{[k]}) = \bigl(E_{m - 1}(Q)\bigr)^{(m^k - 1)/(m - 1)} \quad (\texttt{bestApprox\_iterated\_self\_exact}, \text{ L1351})$$
  and for every polynomial observable $P$ of degree $d \ge 1$:
  $$E_{d m^k - 1}(P \circ Q^{[k]}) = E_{d - 1}(P) \cdot \bigl(E_{m - 1}(Q)\bigr)^{d(m^k - 1)/(m - 1)} \quad (\texttt{bestApprox\_iterated\_poly\_exact}, \text{ L1376}).$$

### 4.7 Chebyshev Dynamical $0$-$1$ Rigidity Dichotomy (`M7`)

- **Single-Step Extremal Rigidity (`bestApprox_selfMap_le_one_and_eq_iff`, L1399)**: For every degree-$m \ge 1$ polynomial self-map $Q : [-1, 1] \to [-1, 1]$, we have $E_{m - 1}(Q) \le 1$, and $E_{m - 1}(Q) = 1 \iff Q = T_m \lor Q = -T_m$.
- **4-Way Equivalence (`chebyshev_dynamical_zero_one_dichotomy`, L1446)**: For every degree-$m \ge 2$ polynomial self-map $Q : [-1, 1] \to [-1, 1]$, the following four conditions are equivalent (`List.TFAE`):
  1. $Q = T_m \lor Q = -T_m$,
  2. $\forall f \in C([-1, 1]),\; \forall n \in \mathbb{N},\; \forall r < m,\; E_{mn + r}(f \circ Q) = E_n(f)$ (the full $m$-wide Koopman plateau),
  3. $E_{m - 1}(Q) = 1$,
  4. $\neg \operatorname{Tendsto}\bigl(k \mapsto E_{m^k - 1}(Q^{[k]})\bigr)\; \mathrm{atTop}\; (\mathcal{N}\, 0)$.
- **Iterated Decay Corollary (`nonChebyshev_doubly_exponential_collapse`, L1504)**: If $Q \ne T_m$ and $Q \ne -T_m$, then $E_{m - 1}(Q) < 1$, $E_{m^k - 1}(Q^{[k]}) = E_{m - 1}(Q)^{(m^k - 1)/(m - 1)}$ for all $k \ge 1$, and $\lim_{k \to \infty} E_{m^k - 1}(Q^{[k]}) = 0$ (while for every polynomial observable $P$ of degree $d \ge 1$, `bestApprox_iterated_poly_exact`, L1376, gives the exact algebraic identity $E_{d m^k - 1}(P \circ Q^{[k]}) = E_{d-1}(P) \cdot E_{m-1}(Q)^{d(m^k-1)/(m-1)}$).

### 4.8 Parametric & Concrete Corollaries (`M8`)

- **Logistic Family (`logisticPoly`, L1524)**: Defined by $L_\mu(x) = 1 - \mu x^2$, with exact degree `2` (`natDegree_logisticPoly`, L1527), leading coefficient $-\mu$ (`leadingCoeff_logisticPoly`, L1537), interval invariance for $0 \le \mu \le 2$ (`logisticPoly_mapsTo_Icc`, L1542), and Ulam–von Neumann endpoint identity $L_2 = -T_2$ (`logisticPoly_two_eq_neg_T2`, L1551).
- **Logistic Specialization (`logistic_zero_one_transition`, L1559, parametric for $0 < \mu \le 2$)**: For every $0 < \mu \le 2$,
  - $E_{2^k - 1}(L_\mu^{[k]}) = (\mu / 2)^{2^k - 1}$ for all $k \ge 1$;
  - at $\mu = 2$, $E_{2^k - 1}(L_2^{[k]}) = 1$ for all $k \ge 1$;
  - for every $0 < \mu < 2$, $\lim_{k \to \infty} E_{2^k - 1}(L_\mu^{[k]}) = 0$.
- **Cubic Witness (`cubic_surjective_collapse`, L1605)**: For $Q(x) = x^3$, we prove `Set.SurjOn Q.eval (Set.Icc (-1) 1) (Set.Icc (-1) 1)`, exact top-degree error $E_{3^k - 1}(Q^{[k]}) = (1/4)^{(3^k - 1)/2} \to 0$, and contrast with $E_{3^k - 1}(T_3^{[k]}) = 1$ for every $k \ge 1$.
- **Non-Autonomous Concrete Witness (`nonautonomous_logistic_cubic_witness`, L1667)**: For $Q_1(x) = 1 - \frac{3}{2} x^2$ and $Q_2(x) = x^3$, $E_5(Q_2 \circ Q_1) = 27 / 256$.

---

## 5. Literature Attribution & v5.1 Declarations

### 5.1 References

1. **E. W. Cheney (1966)**, *Introduction to Approximation Theory*, McGraw-Hill, New York (2nd ed. AMS Chelsea 1982) — textbook symmetry/even-function best-approximation invariance (`m = 2`).
2. **T. J. Rivlin (1990)**, *Chebyshev Polynomials: From Approximation Theory to Algebra and Number Theory*, 2nd ed., John Wiley & Sons, New York — Chebyshev extremal theorem $E_{d-1}(P) = |\mathrm{lc}(P)| / 2^{d-1}$ and symmetry invariance.
3. **V. Totik (2001)**, *"Polynomial inverse images and polynomial inequalities"*, *Acta Mathematica* **187**(1), 139–160, DOI `10.1007/BF02392833`.
4. **F. Peherstorfer (2001)**, *"Deformation of minimal polynomials and approximation of several intervals by an inverse polynomial mapping"*, *Journal of Approximation Theory* **111**(2), 180–195, DOI `10.1006/jath.2001.3571`.
5. **S. M. Ulam & J. von Neumann (1947)**, *"On combination of stochastic and deterministic processes"*, *Bulletin of the American Mathematical Society* **53**(11), p. 1120.
6. **R. L. Adler & T. J. Rivlin (1964)**, *"Ergodic and mixing properties of Chebyshev polynomials"*, *Proceedings of the American Mathematical Society* **15**(5), 794–796 — classical source for arcsine measure preservation under Chebyshev maps `integral_muCheb_comp_T` (`M4`).

### 5.2 Author Claim Table (v5 §4.2(3))

| ID | Claim Summary & Document Location | Provenance (`P/C/A/G/L`) | Lean Declaration | Lean Scope |
| :---: | :--- | :---: | :--- | :---: |
| `C1` | Self-map pullback monotonicity $E_{m^k n}(f \circ Q^{[k]}) \le E_n(f)$ (§3 `M1`, §4.1) | `L` | `bestApprox_comp_le` (`L309`), `bestApprox_comp_iter_le` (`L330`) | `Universal` |
| `C2` | Cyclic-shift cosine averaging projection from $\mathcal{P}_{mn+r}$ onto $\mathcal{P}_n \circ T_m$ (§3 `M2`, §4.2) | `L` | `dihedralAvg_cos` (`L341`), `dihedralAvg_poly_eq_comp_T` (`L480`) | `Universal` |
| `C3` | Uniform $L^\infty$ plateau $E_{mn+r}(f \circ T_m) = E_n(f)$ & best-approximant transfer (§3 `M3`, §4.3) | `L` | `chebyshev_koopman_plateau_Linf` (`L550`), `chebyshev_bestApprox_transfer_iff` (`L620`) | `Universal` |
| `C4` | Weighted $L^p(\mu_{\mathrm{Cheb}})$ plateau $E_{mn+r}^{(p)}(f \circ T_m) = E_n^{(p)}(f)$ via native `eLpNorm` (§3 `M4`, §4.4) | `L` | `muCheb` (`L641`), `chebyshev_koopman_plateau_Lp` (`L835`), `chebyshev_koopman_plateau_Lp_iter` (`L1001`) | `Universal` (`1 ≤ p < ∞`) |
| `C5` | Classical top-degree error $E_{d-1}(P) = \|\mathrm{lc}(P)\|/2^{d-1}$ & uniqueness (§3 `M5`, §4.5) | `L` | `bestApprox_top_eq_leadingCoeff` (`L1025`), `bestApprox_top_unique` (`L1111`) | `Universal` |
| `C6` | Non-autonomous & iterated top-degree error composition factorization (§3 `M6`, §4.6) | `L` | `bestApprox_top_comp` (`L1184`), `bestApprox_nonautonomous_comp_fin` (`L1257`), `bestApprox_iterated_poly_exact` (`L1376`) | `Universal` |
| `C7` | 4-way `List.TFAE` equivalence characterizing $Q = \pm T_m$ and decay for $Q \ne \pm T_m$ (§3 `M7`, §4.7) | `L` | `bestApprox_selfMap_le_one_and_eq_iff` (`L1399`), `chebyshev_dynamical_zero_one_dichotomy` (`L1446`), `nonChebyshev_doubly_exponential_collapse` (`L1504`) | `Universal` |
| `C8` | Logistic family $E_{2^k - 1}(L_\mu^{[k]}) = (\mu/2)^{2^k - 1}$ ($0 < \mu \le 2$) (§3 `M8`, §4.8) | `L` | `logistic_zero_one_transition` (`L1559`) | `Parametric` (`0 < μ ≤ 2`) |
| `C9` | Cubic $x^3$ collapse $(1/4)^{(3^k - 1)/2} \to 0$ vs. $T_3$ and $E_5(x^3 \circ (1 - \frac{3}{2}x^2)) = 27/256$ (§3 `M8`, §4.8) | `L` | `cubic_surjective_collapse` (`L1605`), `nonautonomous_logistic_cubic_witness` (`L1667`) | `Single-Instance` |

### 5.3 Closest-Known-Theorem Declaration (v5 §4.2(4))

| Claim ID | Closest Known Theorem & Citation | Est. Derivation Length | Honest Overlap / Classification Note |
| :---: | :--- | :---: | :--- |
| `C1` | Elementary substitution $p \mapsto p \circ Q$ in $\inf_{\deg q \le mn} \|f \circ Q - q\|$ | `1–2 lines` | Direct substitution inequality. |
| `C2`–`C4` | Textbook $m = 2$ even-function best-approximation theorem (Cheney 1966; Rivlin 1990) | `~5 lines` (cyclic-shift averaging $\theta \mapsto \theta + 2\pi k/m$) | Elementary symmetry-averaging generalization; formalized over native `MeasureTheory.eLpNorm` and `muCheb` (v5.1 audit status: Tier 3 (Locked Conditional — Remediation Pending)). |
| `C5` | Chebyshev extremal theorem $E_{d-1}(P) = \|\mathrm{lc}(P)\|/2^{d-1}$ (Rivlin 1990; Mathlib4 `Polynomial.Chebyshev.coeff_le_of_forall_abs_le_one`) | `1–2 lines` | Classical textbook theorem restated in terms of `bestApprox`. |
| `C6`–`C9` | Chebyshev formula `C5` + $\mathrm{lc}(P \circ Q) = \mathrm{lc}(P)\mathrm{lc}(Q)^d$ | `2–4 lines` (direct algebraic corollaries) | All non-autonomous, iterated, `List.TFAE`, logistic $\mu = 2$, $x^3$, and $27/256$ identities follow directly in 2–4 algebraic lines from `C5` and leading-coefficient multiplication (v5.1 audit status: Tier 3 (Locked Conditional — Remediation Pending)). |

---

## 6. Reproducible Build, Verification & Hygiene Record

```bash
# 1. Full workspace build (0 errors, 0 warnings)
lake build MathlibEven

# 2. 100% public axiom audit (80 / 80 declarations <= {propext, Classical.choice, Quot.sound})
lake env lean VerifyV4_41_2.lean
```

- **Module size**: `1,688` LOC (`MathlibEven/V4/ChebyshevKoopmanEquivariance.lean`).
- **Audited public declarations**: `71` public theorems/lemmas + `9` public definitions/instances = `80 / 80` (`100%` axiom-clean).
- **Static hygiene**: `0` `sorry`, `0` `admit`, `0` `axiom`, `0` `opaque`, `0` `unsafe`, `0` `implemented_by`, `0` `maxHeartbeats`, `0` dead definitions, `0` absolute local paths, `0` CJK characters.
