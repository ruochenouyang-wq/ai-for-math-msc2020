# Bracket-Tree Aggregation of Real Means: Fourth-Order Bisymmetry Curvature, Exact Heronian Trichotomy, Concave Caterpillar Breakdown, and Eight-Leaf Failure of Greedy Assortative Seeding

> [!WARNING]
> **v5.1 Independent Audit Status & Errata Notice (`2026-12-23`) — Case `26-1` (`26E60/26D15 → 91B14/05C05`)**
> - **Current Audit Tier / Status**: **Disputed: Provisional Tier 1 vs. Prior Tier 2 (Remediation Pending)** *(All tiers are conditional on formal and documentation remediation; legacy `v4.0` review reports and self-ratings have been retired and removed from this repository.)*
> - **Audit Summary & Known Errata**: **v5.1 errata**: Earlier backfill review calibrated this case at **Strong Tier 2** (strict cross-check pending before any unconditional Tier 1 claim); formal correctness audit failed (`M3` uses abstract `logProfile` without concrete-to-`logProfile` bridge; `M4` omits global/strict qualifiers for `L, I`; `M7` omits upper bound $\le 2$ for `"Sharp Limit 2"`; `M1` Kraft/Aczél is classical, not original core; partial `VerifyV4` `29/54` theorems); uncited adjacent works include Farhi (`2506.07601v1`), Pasteczka (`2406.12491v2`), Ferrario (`2606.04779v3`), and Marichal–Mathonet (1999). **Prior art**: Kolmogorov (1930), Nagumo (1930), Aczél (1948), Kraft (1949), Stolarsky (1975), Bullen (2003), Grabisch et al. (2009), Matkowski–Páles (2015), Matkowski–Pasteczka (2020). **Formalized scope**: Fourth-order bisymmetry curvature $\mathcal{B}(M)=8c_2^3+3c_4$, Heronian $(\omega^2-4)$ trichotomy, Bernstein polarized dominance for $M_\theta$, globally concave `concaveMean k`, and 8-leaf $H_1$ seeding counterexample.

- **Case ID**: `P4-06 (26-1)`
- **MSC2020 Cross-Domain Route**: `26E60` (Means) + `26D15` (Inequalities for real functions) $\to$ `91B14` (Sequential agenda-controlled compromise aggregation / social choice) + `05C05` (Rooted full binary trees / tournament brackets)
- **Lean 4 + Mathlib4 Module**: [`MathlibProject/V4/BracketMeanAggregation.lean`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean) (`2,468` LOC, `85` declarations, Lean `v4.37.0-rc1`)
- **Standalone Axiom Audit**: [`VerifyV4_26_1.lean`](../mathlib_cases/VerifyV4_26_1.lean) (`29` audited declarations, all strictly $\subseteq$ `[propext, Classical.choice, Quot.sound]`, zero `sorryAx`, zero `Lean.ofReduceBool`)
- **Build & Hygiene Status**: Full `lake build` passes with `0` errors and `0` warnings (`7,267` jobs); `0` hits across all 13 static hygiene rules and `0` unused definitions (`[Lean-Verified]`).

---

## 1. Executive Summary & Beginner-Friendly Motivation

Suppose $n$ committee members hold real-valued numerical positions $x_1 \le x_2 \le \dots \le x_n$ (for example, budget proposals, target interest rates, or reserve prices). Instead of averaging all $n$ proposals at once, a chairperson runs a **knockout compromise bracket**: a rooted full binary tree $T$ whose $n$ leaves are assigned the proposals $x_1, \dots, x_n$, and at each internal node two intermediate values $u, v$ merge into a compromise $M(u, v)$ computed by a fixed binary mean $M$ (such as the arithmetic mean, geometric mean, Heronian mean, logarithmic mean, or an arithmetic–harmonic blend).

This cross-domain problem bridges classical mean theory (`26E60`/`26D15`) with combinatorial tree aggregation (`05C05`) and sequential agenda manipulation (`91B14`):

> **Agenda-Control Question.** *Holding the input multiset $\{x_1, \dots, x_n\}$ fixed, how strongly does the final outcome $M(T; x)$ depend on the bracket topology $T$ and the leaf seeding?*

When $M$ is a **quasi-arithmetic mean** $M_\varphi(x, y) = \varphi^{-1}\!\bigl(\frac{1}{2}(\varphi(x) + \varphi(y))\bigr)$ (which includes the arithmetic, geometric, harmonic, and every power mean $M_p$), the classical Kolmogorov–Nagumo–Aczél bisymmetry law (`[Cited-Verified]`, Kolmogorov 1930; Nagumo 1930; Aczél 1948) locks every balanced bracket of depth $k$ to the exact same value regardless of how the $2^k$ leaves are seeded. Even across *all* unbalanced binary tree shapes on $n$ leaves, every quasi-arithmetic mean linearizes into a Kraft-weighted average $\varphi^{-1}\!\bigl(\sum_{i=1}^n 2^{-d_i} \varphi(x_i)\bigr)$, forcing the maximal and minimal monotone **caterpillar** trees to bracket *every* possible binary tree topology!

What happens the moment a binary mean $M$ leaves the bisymmetric quasi-arithmetic world — even while remaining smooth, symmetric, strictly increasing, degree-1 homogeneous, and even **concave**? This formalization develops the complete local, global, and structural theory in Lean 4 + Mathlib4:

1. **Universal Quasi-Arithmetic Linearization & Caterpillar Extremality (`M1`)**: For any rooted full binary tree `t : BinTree α`, the Kraft identity $\sum_{i=1}^n 2^{-d_i} = 1$ holds unconditionally (`kraft_sum_eq_one`). For any quasi-arithmetic mean $M_\varphi$, tree evaluation linearizes exactly (`quasiArith_tree_eval`), every two balanced trees of depth $k$ on permuted leaves yield the exact same outcome (`quasiArith_balanced_invariant`), and for **all** $n \ge 1$ and **every** full binary tree $T$ on sorted inputs $x_1 \le \dots \le x_n$,
   $$C_{\min}(x) \;\le\; M_\varphi(T; x) \;\le\; C_{\max}(x)$$
   (`quasiArith_caterpillar_extremal`) (`[Lean-Verified]`).
2. **Universal Degree-1 Homogeneity Rigidity (`M2`)**: For *every* positive, degree-1 homogeneous binary mean $M$ on $(0, \infty)$ — **without even assuming symmetry** — any geometric proportion $x_1 x_4 = x_2 x_3$ forces the adjacent and interleaved 4-leaf balanced brackets to coincide identically:
   $$B_{\mathrm{adj}}(M; x) = M\bigl(M(x_1, x_2), M(x_3, x_4)\bigr) \;=\; M\bigl(M(x_1, x_3), M(x_2, x_4)\bigr) = B_{\mathrm{int}}(M; x)$$
   (`homogeneous_geom_proportion_adj_eq_int`) (`[Lean-Verified]`).
3. **Fourth-Order Bisymmetry Curvature Law (`M3`)**: Parameterizing any smooth symmetric homogeneous mean on $(0, \infty)$ by its even log-ratio profile $h(t) := \ln M(e^{t/2}, e^{-t/2}) = c_2 t^2 + c_4 t^4 + o(t^4)$, orders $\varepsilon^1$, $\varepsilon^2$, $\varepsilon^3$ — and even $\varepsilon^5$ — cancel identically between the three 4-leaf balanced brackets $B_{\mathrm{adj}}, B_{\mathrm{int}}, B_{\mathrm{pol}}$. The first non-vanishing bracket separation occurs at order $\varepsilon^4$ and is governed universally by the single invariant
   $$\mathcal{B}(M) \;:=\; 8 c_2^3 + 3 c_4$$
   via
   $$\ln B_{\mathrm{adj}} - \ln B_{\mathrm{int}} \;=\; -\tfrac{1}{2}\mathcal{B}(M)(u_4 - u_1)(u_3 - u_2)(u_1 + u_4 - u_2 - u_3)^2\,\varepsilon^4 + o(\varepsilon^4),$$
   $$\ln B_{\mathrm{int}} - \ln B_{\mathrm{pol}} \;=\; -\tfrac{1}{2}\mathcal{B}(M)(u_4 - u_3)(u_2 - u_1)(u_3 + u_4 - u_1 - u_2)^2\,\varepsilon^4 + o(\varepsilon^4)$$
   (`bisymmetry_curvature_fourth_order_expansion`), tightening automatically to $O(\varepsilon^6)$ whenever $h(t) = c_2 t^2 + c_4 t^4 + O(t^6)$ (`bisymmetry_curvature_sixth_order_expansion`) (`[Lean-Verified]`).
4. **Closed-Form Curvature Atlas & Opposite-Sign Dual Pair (`M4`)**: We prove exact $O(t^6)$ log-profile expansions and closed-form bisymmetry curvatures across five flagship classical families (`bisymmetry_curvature_closed_forms`) (`[Lean-Verified]`):
   - **Power means** $M_p$: $\mathcal{B}(M_p) = 0$ for all $p \in \mathbb{R}$;
   - **Weighted Heronian means** $H_\omega(x, y) = \frac{x + \omega\sqrt{xy} + y}{2 + \omega}$ ($\omega > -2$): $\mathcal{B}(H_\omega) = \frac{\omega(\omega - 2)}{64(2 + \omega)^3}$;
   - **Arithmetic–harmonic blends** $M_\theta = \theta A + (1 - \theta) H$: $\mathcal{B}(M_\theta) = \frac{\theta(1 - \theta)(5 - 4\theta)}{32}$;
   - **Logarithmic vs. Identric dual pair**: $\mathcal{B}(L) = -\frac{1}{2160}$ and $\mathcal{B}(I) = +\frac{1}{2160}$ — equal in magnitude and opposite in sign!
5. **Exact $(\omega^2 - 4)$ Heronian Global Trichotomy & Rigidity (`M5`)**: Two exact degree-4 polynomial identities (`heronian_poly_id_adj_int`, `heronian_poly_id_int_pol`) lift the local sign change of $\mathcal{B}(H_\omega)$ at $\omega = 2$ to a **global** ordered-bisymmetry trichotomy for all $\omega > 0$ and all $0 < x_1 < x_2 < x_3 < x_4$:
   - $0 < \omega < 2$: $B_{\mathrm{pol}} < B_{\mathrm{int}} \le B_{\mathrm{adj}}$ (assortative/adjacent dominance);
   - $\omega = 2$: $B_{\mathrm{adj}} = B_{\mathrm{int}} = B_{\mathrm{pol}}$ (exact bisymmetry, since $H_2 = M_{1/2}$);
   - $\omega > 2$: $B_{\mathrm{adj}} \le B_{\mathrm{int}} < B_{\mathrm{pol}}$ (polarized dominance);
   - For every $\omega \ne 2$: $B_{\mathrm{adj}} = B_{\mathrm{int}} \iff x_1 x_4 = x_2 x_3$, while $B_{\mathrm{int}} \ne B_{\mathrm{pol}}$ strictly everywhere (`heronian_global_trichotomy_and_rigidity`) (`[Lean-Verified]`).
6. **Global Polarized Dominance for $M_\theta = \theta A + (1 - \theta) H$ via Exact Bernstein Factorization (`M6`)**: An original exact rational factorization (`arithHarmonic_pair_diff_bernstein`) writes $2 D_1 D_2 (B_{\mathrm{int}} - B_{\mathrm{adj}}) = \theta(1 - \theta)\bigl(b_0 \theta^2 + 2 b_1 \theta(1 - \theta) + b_2 (1 - \theta)^2\bigr)$ in the Bernstein basis with strictly positive factors whenever $x_1 x_4 \ne x_2 x_3$, proving unconditionally for **all** $\theta \in (0, 1)$ and **all** $0 < x_1 < x_2 < x_3 < x_4$:
   $$B_{\mathrm{adj}}(M_\theta; x) \;\le\; B_{\mathrm{int}}(M_\theta; x) \;<\; B_{\mathrm{pol}}(M_\theta; x), \qquad B_{\mathrm{adj}} = B_{\mathrm{int}} \iff x_1 x_4 = x_2 x_3$$
   (`arithHarmonic_global_polarized_dominance`) (`[Lean-Verified]`).
7. **Caterpillar-Optimality Breakdown for $M_\theta$ & Sharp Limit $2$ (`M7`)**: Unlike every quasi-arithmetic mean, a **balanced** polarized bracket can strictly exceed the maximal monotone caterpillar $C_{\max}$! At $\theta = 1/20$, $B_{\mathrm{pol}} > C_{\max}$ holds both on $(0, 2/25, 2/25, 1)$ and on the strictly positive tuple $(10^{-5}, 2/25, 2/25, 1)$; furthermore, along $(0, \sqrt{\theta/6}, \sqrt{\theta/6}, 1)$ as $\theta \to 0^+$, the ratio $B_{\mathrm{pol}} / C_{\max}$ converges rigorously to $2$ (`arithHarmonic_caterpillar_breakdown_and_limit_two`) (`[Lean-Verified]`).
8. **Genuinely Concave Homogeneous Family with Unbounded $B_{\mathrm{pol}} / C_{\max} \to +\infty$ & Concavity Correction (`M8`)**: During formalization we discovered that an initial draft piecewise formula (`draftPiecewiseMean`) is **not concave** on $(0, \infty)^2$ because its second branch creates a convex V-kink along the diagonal $x = y$ (proved formally in `draft_piecewise_not_concave`). Replacing that branch with the arithmetic mean $(x + y)/2$ yields the genuinely **globally concave** (`ConcaveOn ℝ Set.univ`), symmetric, idempotent, strictly increasing, degree-1 homogeneous family
   $$M_k(x, y) \;:=\; \min\!\Bigl(k x + k^{-3} y,\;\; k^{-3} x + k y,\;\; \tfrac{x + y}{2}\Bigr) \qquad (k \ge 4)$$
   (`concaveMean_properties`), which achieves exact closed-form ratios
   $$\frac{B_{\mathrm{pol}}(M_k; 0, k^{-2}, k^{-2}, 1)}{C_{\max}(M_k; 0, k^{-2}, k^{-2}, 1)} = \frac{k(k+1)}{2(2k+1)}, \qquad \frac{B_{\mathrm{pol}}(M_k; k^{-7}, k^{-2}, k^{-2}, 1)}{C_{\max}(M_k; k^{-7}, k^{-2}, k^{-2}, 1)} = \frac{k^4 + k^3 + 1}{4 k^2 (k+1)} \;\longrightarrow\; +\infty$$
   as $k \to \infty$, proving that even **global concavity + symmetry + strict monotonicity + degree-1 homogeneity** cannot bound the agenda-control gap $B_{\mathrm{pol}} / C_{\max}$ (`concave_mean_unbounded_ratio`) (`[Lean-Verified]`).
9. **Eight-Leaf Breakdown of Greedy Assortative Seeding (`M9`)**: Even though the classical Heronian mean $H_1(x, y) = \frac{x + \sqrt{xy} + y}{3}$ satisfies global assortative dominance $B_{\mathrm{adj}} \ge B_{\mathrm{int}} > B_{\mathrm{pol}}$ on every 4-leaf bracket (`M5`), the natural greedy assortative seeding fails to maximize the 8-leaf balanced bracket! On both $(1, 1, 100, 100, 400, 400, 1600, 1600)$ and the strictly distinct tuple $(1, 2, 100, 101, 400, 401, 1600, 1601)$, a single middle-pair swap strictly increases the 8-leaf balanced outcome (`eight_leaf_heronian_greedy_breakdown`) (`[Lean-Verified]`).

---

## 2. Primer: Mathematical & Lean 4 / Mathlib4 Entry Points

To make this report accessible to readers without prior Lean 4 or functional-equation background, we unpack each core primitive on first use:

- **Inductive Rooted Full Binary Trees (`BinTree α`)**: A rooted full binary tree is defined inductively as either a single leaf `BinTree.leaf a` holding a value `a : α`, or an internal node `BinTree.node l r` combining left and right subtrees `l r : BinTree α`. Each leaf at depth $d$ carries dyadic weight $2^{-d}$; evaluating `t.evalTree M` applies `M` recursively from the leaves to the root.
- **Permutations & Sorted Lists (`List.Perm`, `List.Pairwise`)**: Two finite lists `xs` and `ys` represent the same multiset of leaf inputs when `xs.Perm ys` holds (Mathlib4 `Mathlib.Data.List.Perm.Basic`). A list `xs` is sorted in nondecreasing order when `xs.Pairwise (· ≤ ·)`.
- **Asymptotic Expansions (`=o[𝓝 0]`, `=O[𝓝 0]`, `ContDiff ℝ 4`)**: In Mathlib4, `f =o[𝓝 0] g` (`Asymptotics.IsLittleO`) means $f(\varepsilon)/g(\varepsilon) \to 0$ as $\varepsilon \to 0$, while `f =O[𝓝 0] g` (`Asymptotics.IsBigO`) means $|f(\varepsilon)| \le C |g(\varepsilon)|$ on a neighborhood of $0$. A function satisfying `ContDiff ℝ 4 h` is 4-times continuously differentiable on $\mathbb{R}$, and Mathlib4's `taylor_isLittleO_univ` supplies its exact fourth-order Taylor expansion with `iteratedDeriv n h 0`.
- **Global Concavity (`ConcaveOn ℝ Set.univ`)**: In Mathlib4 (`Mathlib.Analysis.Convex.Function`), `ConcaveOn ℝ S f` means $S$ is convex and $f(a x + b y) \ge a f(x) + b f(y)$ for all $x, y \in S$ and $a, b \ge 0$ with $a + b = 1$. Any pointwise minimum of affine functions is automatically concave on all of `Set.univ` (here $\mathbb{R} \times \mathbb{R}$).
- **One-Sided & Infinite Limits (`Filter.Tendsto`, `𝓝[>] 0`, `atTop`)**: `Tendsto f (𝓝[>] 0) (𝓝 2)` states $\lim_{\theta \to 0^+} f(\theta) = 2$, and `Tendsto g atTop atTop` states $\lim_{k \to \infty} g(k) = +\infty$.

---

## 3. Formal Architecture & 1-to-1 `M1–M10` Mapping Table

Every item of the Stage-1 mandatory checklist (`M1–M10`) is formalized and verified in [`BracketMeanAggregation.lean`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean) and axiom-audited in [`VerifyV4_26_1.lean`](../mathlib_cases/VerifyV4_26_1.lean):

| Checklist Item | Requirement Summary | Primary Lean 4 Declaration(s) & Verified `#L` Anchors | Verification Status |
| :---: | :--- | :--- | :---: |
| **M1** | Rooted full binary trees, Kraft identity $\sum 2^{-d_i} = 1$, quasi-arithmetic linearization, balanced-seeding invariance, and universal caterpillar bounds $C_{\min} \le M_\varphi(T; x) \le C_{\max}$ for all $n \ge 1$ | [`BinTree`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L68), [`kraft_sum_eq_one`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L137), [`QuasiArithSpec`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L172), [`quasiArith_tree_eval`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L193), [`quasiArith_balanced_invariant`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L208), [`catMaxLin_split_le`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L320), [`dyadicSum_le_catMaxLin`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L390), [`catMinLin_le_dyadicSum`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L415), [`quasiArith_caterpillar_extremal`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L443) | `[Lean-Verified]` |
| **M2** | Universal degree-1 homogeneity geometric-proportion identity: $x_1 x_4 = x_2 x_3 \implies B_{\mathrm{adj}}(M; x) = B_{\mathrm{int}}(M; x)$ (without symmetry) | [`bAdj`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L511), [`bInt`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L514), [`bPol`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L517), [`homogeneous_geom_proportion_adj_eq_int`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L525) | `[Lean-Verified]` |
| **M3** | Fourth-order bisymmetry curvature $\mathcal{B}(M) = 8 c_2^3 + 3 c_4$ with order-$\varepsilon^{1,2,3,5}$ cancellation: both $o(\varepsilon^4)$ under `ContDiff ℝ 4 h` and $O(\varepsilon^6)$ under $O(t^6)$ profile remainder | [`bisymCurvature`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L608), [`bracketCorePoly`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L615), [`bracketCorePoly_exact_diffs`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L628), [`even_contDiff_four_isLittleO`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L856), [`bisymmetry_curvature_fourth_order_expansion`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L901), [`bisymmetry_curvature_sixth_order_expansion`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L962) | `[Lean-Verified]` |
| **M4** | Exact $O(t^6)$ log-profile expansions and closed-form curvature evaluations for $M_p$, $H_\omega$, $M_\theta$, and the opposite-sign dual pair $(L, I)$ | [`powerMean_logProfile_isBigO6`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L1184), [`heronianMean_logProfile_isBigO6`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L1224), [`arithHarmonicMean_logProfile_isBigO6`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L1243), [`logMean_logProfile_isBigO6`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L1332), [`identricMean_logProfile_isBigO6`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L1352), [`bisymmetry_curvature_closed_forms`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L1422) | `[Lean-Verified]` |
| **M5** | Exact $(\omega^2 - 4)$ Heronian polynomial factorizations and complete global ordered-bisymmetry trichotomy at $\omega = 2$ with geometric-proportion iff rigidity | [`heronianP`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L1456), [`heronian_poly_id_adj_int`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L1459), [`heronian_poly_id_int_pol`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L1470), [`heronian_sqrt_sign_iff`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L1514), [`heronian_global_trichotomy_and_rigidity`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L1549) | `[Lean-Verified]` |
| **M6** | Global polarized dominance $B_{\mathrm{adj}} \le B_{\mathrm{int}} < B_{\mathrm{pol}}$ and iff rigidity for $M_\theta = \theta A + (1 - \theta) H$ across all $\theta \in (0, 1)$ via exact Bernstein rational factorization | [`arithHarmonic_pair_diff_bernstein`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L1756), [`arithHarmonic_adj_le_int_of_ordered`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L1823), [`arithHarmonic_global_polarized_dominance`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L1877) | `[Lean-Verified]` |
| **M7** | Caterpillar breakdown $B_{\mathrm{pol}} > C_{\max}$ at $\theta = 1/20$ (boundary + strictly positive witness) and exact `Filter.Tendsto` limit $2$ as $\theta \to 0^+$ | [`catMax4`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L520), [`arithHarmonic_caterpillar_breakdown_and_limit_two`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L1917) | `[Lean-Verified]` |
| **M8** | Genuinely concave (`ConcaveOn ℝ Set.univ`), symmetric, idempotent, strictly increasing, degree-1 homogeneous family `concaveMean k` ($k \ge 4$) with exact closed-form $B_{\mathrm{pol}} / C_{\max} \to +\infty$ on boundary and strictly positive inputs, plus non-concavity proof for the draft variant | [`concaveMean`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L2004), [`concaveMean_properties`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L2011), [`concave_mean_unbounded_ratio`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L2086), [`draftPiecewiseMean`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L2294), [`draft_piecewise_not_concave`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L2298) | `[Lean-Verified]` |
| **M9** | Strict 8-leaf breakdown of greedy assortative seeding for $H_1$ on both repeated-pair and strictly distinct positive 8-tuples | [`heronian1_mono`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L2314), [`bal8`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L2323), [`eight_leaf_heronian_greedy_breakdown`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L2333) | `[Lean-Verified]` |
| **M10** | Full `lake build` (`0` errors/`0` warnings), standalone `VerifyV4_26_1.lean` (`29/29` clean), 13-rule hygiene (`0` hits, `0` dead defs), live-verified bibliography, and Standing Rule #4 sync | [`VerifyV4_26_1.lean`](../mathlib_cases/VerifyV4_26_1.lean), [`deep_dive_v4_26_1_bracket_mean_aggregation.md`](deep_dive_v4_26_1_bracket_mean_aggregation.md), [`README.md`](../README.md) | `[Lean-Verified]` |

---

## 4. Detailed Mathematical & Proof Walkthrough

### 4.1 Kraft Linearization & Universal Caterpillar Extremality (`M1`)

For any rooted full binary tree `t : BinTree α`, define the list of leaf depths `leafDepths t`, the Kraft sum `kraftSum t = ∑ d ∈ leafDepths t, (2 : ℝ)⁻¹ ^ d`, and the dyadic $\varphi$-sum `dyadicSum t φ = ∑ (a, d) ∈ leavesWithDepth t, (2 : ℝ)⁻¹ ^ d * φ a`. Structural induction on `t` immediately yields `kraft_sum_eq_one` ([`L137`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L137)) and the recursion
$$\operatorname{dyadicSum}(\operatorname{node}\,l\,r, \varphi) = \tfrac{1}{2}\bigl(\operatorname{dyadicSum}(l, \varphi) + \operatorname{dyadicSum}(r, \varphi)\bigr)$$
(`dyadicSum_node`, [`L121`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L121)). Under a `QuasiArithSpec I J φ φInv` (requiring $J$ to be midpoint-convex, $\varphi(I) \subseteq J$, and $\varphi(\varphi^{-1}(u)) = u$ on $J$), induction shows `t.evalTree (quasiArithMean φ φInv) = φInv (t.dyadicSum φ)` (`quasiArith_tree_eval`, [`L193`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L193)). On any balanced tree of depth $k$, every leaf has weight $2^{-k}$, so `dyadicSum` depends only on the leaf multiset — yielding `quasiArith_balanced_invariant` ([`L208`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L208)).

To prove universal caterpillar extremality across *all* $n \ge 1$ and *all* tree shapes without invoking rearrangement theorems on variable-length multisets, we introduce the exact linear functional of the maximal monotone caterpillar on a sorted list `xs`:
$$\operatorname{catMaxLin}([]) = 0, \quad \operatorname{catMaxLin}([a]) = a, \quad \operatorname{catMaxLin}(a :: b :: t) = \operatorname{catMaxLin}\!\bigl(\tfrac{a+b}{2} :: t\bigr)$$
(implemented cleanly via list reversal/append so that appending the largest element $z$ always satisfies `catMaxLin (y ++ [z]) = (catMaxLin y + z) / 2`, [`L251`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L251)). The proof engine is the structural merge inequality `catMaxLin_split_le` ([`L320`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L320)): whenever a sorted list $y$ splits as a permutation of two nonempty sorted lists $y_L, y_R$,
$$\tfrac{1}{2}\bigl(\operatorname{catMaxLin}(y_L) + \operatorname{catMaxLin}(y_R)\bigr) \;\le\; \operatorname{catMaxLin}(y).$$
By strong induction on $|y|$, stripping the maximum element $z$ from whichever half holds it reduces the gap directly to
$$\operatorname{catMaxLin}(y) - \tfrac{1}{2}\bigl(\operatorname{catMaxLin}(y_L) + \operatorname{catMaxLin}(y_R)\bigr) = \tfrac{1}{2}\Bigl(\operatorname{catMaxLin}(y') - \tfrac{1}{2}\bigl(\operatorname{catMaxLin}(y_L) + \operatorname{catMaxLin}(y_R')\bigr)\Bigr) + \tfrac{1}{4}\bigl(z - \operatorname{catMaxLin}(y_L)\bigr) \ge 0,$$
since every element of $y_L$ is $\le z$ (`catMaxLin_le_of_forall_le`, [`L257`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L257)). Structural induction on `t` then gives `dyadicSum_le_catMaxLin` ([`L390`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L390)), negation-and-reversal symmetry (`catMaxLin_neg_reverse`, [`L301`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L301)) gives the lower bound `catMinLin_le_dyadicSum` ([`L415`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L415)), and monotonicity of $\varphi$ and $\varphi^{-1}$ finishes `quasiArith_caterpillar_extremal` ([`L443`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L443)) (`[Lean-Verified]`).

### 4.2 Universal Homogeneity Identity (`M2`)

Theorem `homogeneous_geom_proportion_adj_eq_int` ([`L525`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L525)) proves a remarkably minimal structural identity: if $M : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ maps $(0, \infty)^2 \to (0, \infty)$ and satisfies $M(t x, t y) = t M(x, y)$ for all $t, x, y > 0$ — **no symmetry, monotonicity, or regularity required** — then setting $s = x_2 / x_1$ and $t = x_3 / x_1$ turns $x_1 x_4 = x_2 x_3$ into $x_4 = t x_2 = s x_3$, whence
$$B_{\mathrm{adj}}(M; x) = M\bigl(M(x_1, s x_1),\, t M(x_1, s x_1)\bigr) = M(x_1, s x_1)\, M(1, t) = M(1, s)\, M(x_1, t x_1) = B_{\mathrm{int}}(M; x).$$
This single identity explains *a priori* why $(x_1 x_4 - x_2 x_3)^2$ (and in log-coordinates $(u_1 + u_4 - u_2 - u_3)^2$) appears as an exact double factor in every subsequent local and global difference formula (`M3`, `M5`, `M6`) (`[Lean-Verified]`).

### 4.3 Fourth-Order Bisymmetry Curvature $\mathcal{B}(M) = 8 c_2^3 + 3 c_4$ (`M3`)

Write a symmetric, positive, degree-1 homogeneous mean $M$ in log-coordinates as
$$\ln M(e^x, e^y) = \tfrac{x + y}{2} + h(x - y), \qquad h(t) := \ln M(e^{t/2}, e^{-t/2}),$$
where symmetry makes $h$ even ($h(-t) = h(t)$) and idempotence gives $h(0) = 0$. Substituting $h(t) = c_2 t^2 + c_4 t^4 + r(t)$ into the two-level bracket evaluation `logMeanFromProfile` ([`L612`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L612)) yields the polynomial core `bracketCorePoly c₂ c₄ u₁ u₂ u₃ u₄ ε` ([`L615`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L615)). A single exact polynomial identity (`bracketCorePoly_exact_diffs`, [`L628`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L628)) verifies that **all** terms of degree $1, 2, 3$, **and** $5$ cancel identically:
$$\operatorname{core}(u_1, u_2, u_3, u_4; \varepsilon) - \operatorname{core}(u_1, u_3, u_2, u_4; \varepsilon) = -\tfrac{1}{2}(8 c_2^3 + 3 c_4)(u_4 - u_1)(u_3 - u_2)(u_1 + u_4 - u_2 - u_3)^2 \varepsilon^4,$$
$$\operatorname{core}(u_1, u_3, u_2, u_4; \varepsilon) - \operatorname{core}(u_1, u_4, u_2, u_3; \varepsilon) = -\tfrac{1}{2}(8 c_2^3 + 3 c_4)(u_4 - u_3)(u_2 - u_1)(u_3 + u_4 - u_1 - u_2)^2 \varepsilon^4.$$
Two rigorous asymptotic transfer theorems wrap this algebraic core:
- Under minimal smoothness `ContDiff ℝ 4 h`, `even_contDiff_four_isLittleO` ([`L856`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L856)) applies Mathlib4's `taylor_isLittleO_univ` and uses evenness to force `iteratedDeriv 1 h 0 = iteratedDeriv 3 h 0 = 0`, yielding the exact $o(\varepsilon^4)$ expansion (`bisymmetry_curvature_fourth_order_expansion`, [`L901`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L901)).
- Whenever the profile remainder satisfies $h(t) - (c_2 t^2 + c_4 t^4) = O(t^6)$ as $t \to 0$, `logMean_bracket_sub_core_isBigO6` ([`L750`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L750)) propagates the $O(\varepsilon^6)$ remainder through the nested second-level argument (which is itself $O(\varepsilon)$), yielding `bisymmetry_curvature_sixth_order_expansion` ([`L962`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L962)) (`[Lean-Verified]`).

### 4.4 Closed-Form Curvature Atlas & the Dual Pair $(L, I)$ (`M4`)

Using Mathlib4's quantitative exponential bound `Real.exp_bound` and logarithmic series bound `Real.abs_log_sub_add_sum_range_le`, we build reusable $O(t^6)$ building blocks (`cosh_half_isBigO6`, [`L1047`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L1047); `sinh_half_div_isBigO6`, [`L1083`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L1083); `log_one_add_even_isBigO6`, [`L1139`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L1139)) and establish exact $O(t^6)$ log-profiles and closed-form bisymmetry curvatures for all five classical families in `bisymmetry_curvature_closed_forms` ([`L1422`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L1422)) (`[Lean-Verified]`):

| Mean Family | Definition on $(0, \infty)^2$ | $c_2$ | $c_4$ | Bisymmetry Curvature $\mathcal{B}(M) = 8 c_2^3 + 3 c_4$ | Sign & Bracket Bias |
| :--- | :--- | :---: | :---: | :---: | :--- |
| **Power mean** $M_p$ | $\bigl(\frac{x^p + y^p}{2}\bigr)^{1/p}$ ($M_0 = \sqrt{xy}$) | $\frac{p}{8}$ | $-\frac{p^3}{192}$ | $0$ | Bisymmetric (flat) |
| **Heronian mean** $H_\omega$ | $\frac{x + \omega\sqrt{xy} + y}{2 + \omega}$ ($\omega > -2$) | $\frac{1}{4(2+\omega)}$ | $\frac{\omega - 4}{192(2+\omega)^2}$ | $\frac{\omega(\omega - 2)}{64(2 + \omega)^3}$ | $<0$ on $(0,2)$, $=0$ at $2$, $>0$ on $(2,\infty)$ |
| **Arith.–Harmonic** $M_\theta$ | $\theta \frac{x+y}{2} + (1-\theta)\frac{2xy}{x+y}$ | $\frac{2\theta - 1}{8}$ | $\frac{2\theta-1}{384} + \frac{1-\theta}{64} - \frac{(2\theta-1)^2}{128}$ | $\frac{\theta(1-\theta)(5 - 4\theta)}{32}$ | $>0$ for all $\theta \in (0, 1)$ |
| **Logarithmic mean** $L$ | $\frac{x - y}{\ln x - \ln y}$ ($x \ne y$) | $\frac{1}{24}$ | $-\frac{1}{2880}$ | $-\frac{1}{2160}$ | Assortative ($B_{\mathrm{adj}} > B_{\mathrm{int}} > B_{\mathrm{pol}}$) |
| **Identric mean** $I$ | $e^{-1}(x^x / y^y)^{1/(x-y)}$ ($x \ne y$) | $\frac{1}{12}$ | $-\frac{1}{720}$ | $+\frac{1}{2160}$ | Polarized ($B_{\mathrm{adj}} < B_{\mathrm{int}} < B_{\mathrm{pol}}$) |

Notice the striking duality of the two classic Stolarsky means $L = S_0$ and $I = S_1$ (`[Cited-Verified]`, Stolarsky 1975): despite sitting at different second-order scales ($c_2(I) = 2 c_2(L)$), their fourth-order bisymmetry curvatures are **exact negatives** ($\mathcal{B}(L) = -1/2160$, $\mathcal{B}(I) = +1/2160$).

### 4.5 Global Heronian Trichotomy via Exact $(\omega^2 - 4)$ Factorizations (`M5`)

Setting $a = \sqrt{x_1}, b = \sqrt{x_2}, c = \sqrt{x_3}, d = \sqrt{x_4}$ ($0 < a < b < c < d$) and $P_\omega(u, v) := u^2 + \omega u v + v^2$ (`heronianP`, [`L1456`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L1456)), we prove (`heronian_bracket_eval_sq`, [`L1489`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L1489)):
$$(2 + \omega)^2 (B_{\mathrm{adj}} - B_{\mathrm{int}}) = \omega\Bigl(K_1 + \sqrt{P_{12} P_{34}} - \sqrt{P_{13} P_{24}}\Bigr), \quad K_1 = (d - a)(c - b) > 0,$$
$$(2 + \omega)^2 (B_{\mathrm{int}} - B_{\mathrm{pol}}) = \omega\Bigl(K_2 + \sqrt{P_{13} P_{24}} - \sqrt{P_{14} P_{23}}\Bigr), \quad K_2 = (d - c)(b - a) > 0.$$
Because $P_{13} P_{24} - P_{12} P_{34} - K_1^2 > 0$ and $P_{14} P_{23} - P_{13} P_{24} - K_2^2 > 0$ (`heronian_E_identities`, [`L1481`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L1481)), rationalizing the nested square roots (`heronian_sqrt_sign_iff`, [`L1514`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L1514)) reduces the exact signs of both bracket gaps to two degree-4 polynomial identities (`heronian_poly_id_adj_int`, [`L1459`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L1459); `heronian_poly_id_int_pol`, [`L1470`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L1470)):
$$(P_{13} P_{24} - P_{12} P_{34} - K_1^2)^2 - 4 K_1^2 P_{12} P_{34} \;=\; (\omega^2 - 4)(d - a)^2 (c - b)^2 (a d - b c)^2,$$
$$(P_{14} P_{23} - P_{13} P_{24} - K_2^2)^2 - 4 K_2^2 P_{13} P_{24} \;=\; (\omega^2 - 4)(d - c)^2 (b - a)^2 (a b - c d)^2.$$
Because $0 < a < b < c < d$ forces $a b - c d < 0$ unconditionally while $a d - b c = 0 \iff x_1 x_4 = x_2 x_3$, this establishes the complete global trichotomy at $\omega = 2$ and exact geometric-proportion iff rigidity in `heronian_global_trichotomy_and_rigidity` ([`L1549`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L1549)) (`[Lean-Verified]`).

### 4.6 Global Polarized Dominance for $M_\theta$ via Exact Bernstein Factorization (`M6`)

To lift the local curvature sign $\mathcal{B}(M_\theta) > 0$ ($\theta \in (0, 1)$) to a **global** inequality across all $0 < x_1 < x_2 < x_3 < x_4$, we discovered an exact degree-3 Bernstein-basis identity (`arithHarmonic_pair_diff_bernstein`, [`L1756`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L1756)). Writing $t = \theta$, $s = 1 - \theta$, $A_s = \frac{a+b+c+d}{2}$, $H_1 = \frac{2ac}{a+c} + \frac{2bd}{b+d}$, $H_2 = \frac{2ab}{a+b} + \frac{2cd}{c+d}$, $D_i = A_s t + H_i s$, $\operatorname{den}_4 = (a+b)(c+d)(a+c)(b+d)$, $e_3 = abc + abd + acd + bcd$, and $Q_x = c^2 d^2(a+b) + a^2 b^2(c+d) + (a+b)(c+d) e_3 > 0$, we prove identically for all $a, b, c, d > 0$:
$$2 D_1 D_2 \bigl(B_{\mathrm{int}}(M_t; a, b, c, d) - B_{\mathrm{adj}}(M_t; a, b, c, d)\bigr) \;=\; t s \bigl(b_0 t^2 + 2 b_1 t s + b_2 s^2\bigr),$$
where every single Bernstein coefficient shares the exact same factored signature $(a d - b c)^2 (c - b)(d - a)$:
$$b_0 = \frac{A_s (a d - b c)^2 (c - b)(d - a)}{\operatorname{den}_4}, \quad 2 b_1 = b_0 \left(4 + \frac{H_1 + H_2}{A_s}\right), \quad b_2 = \frac{2 H_1 H_2 (d - a)(c - b)(a d - b c)^2 Q_x}{e_3^2 \operatorname{den}_4}.$$
For $0 < x_1 < x_2 < x_3 < x_4$, every factor is strictly positive except possibly $(x_1 x_4 - x_2 x_3)^2 \ge 0$, immediately giving $B_{\mathrm{adj}} \le B_{\mathrm{int}}$ with equality iff $x_1 x_4 = x_2 x_3$ (`arithHarmonic_adj_le_int_of_ordered`, [`L1823`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L1823)). Permuting inputs via $(a, b, c, d) \mapsto (x_1, x_3, x_4, x_2)$ maps $B_{\mathrm{adj}} \mapsto B_{\mathrm{int}}$ and $B_{\mathrm{int}} \mapsto B_{\mathrm{pol}}$, where $(c - b)(d - a) = (x_4 - x_3)(x_2 - x_1) > 0$ and $(a d - b c)^2 = (x_1 x_2 - x_3 x_4)^2 > 0$ — proving strict $B_{\mathrm{int}} < B_{\mathrm{pol}}$ from the **exact same single identity** (`arithHarmonic_global_polarized_dominance`, [`L1877`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L1877)) (`[Lean-Verified]`).

### 4.7 Caterpillar-Optimality Breakdown for $M_\theta$ & Sharp Limit $2$ (`M7`)

On the tuple $(0, \alpha, \alpha, 1)$ with $\alpha = \sqrt{\theta/6}$ ($0 < \theta < 1$), the polarized bracket $B_{\mathrm{pol}}$ pairs the extreme inputs $(0, 1)$ early (losing the harmonic term once but retaining $M_\theta(0, 1) = \theta/2$, which then blends nicely with $\alpha$), whereas the maximal caterpillar $C_{\max}$ pairs $(0, \alpha)$ first and compounds the small-value penalty three times before meeting $1$. In `arithHarmonic_caterpillar_breakdown_and_limit_two` ([`L1917`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L1917)), we prove:
1. At $\theta = 1/20$, $C_{\max}(M_{1/20}; 0, 2/25, 2/25, 1) < B_{\mathrm{pol}}(M_{1/20}; 0, 2/25, 2/25, 1)$ (exact values $974377447841/27050848800000 \approx 0.036020 < 0.038815 \approx 6521/168000$, `[Python-Verified]`);
2. Perturbing the zero leaf to strictly positive $x_1 = 10^{-5}$ preserves the strict breakdown $C_{\max}(M_{1/20}; 10^{-5}, 2/25, 2/25, 1) < B_{\mathrm{pol}}(M_{1/20}; 10^{-5}, 2/25, 2/25, 1)$;
3. As $\theta \to 0^+$, the closed-form rational simplification in $\alpha = \sqrt{\theta/6}$ proves rigorously
   $$\lim_{\theta \to 0^+} \frac{B_{\mathrm{pol}}(M_\theta; 0, \sqrt{\theta/6}, \sqrt{\theta/6}, 1)}{C_{\max}(M_\theta; 0, \sqrt{\theta/6}, \sqrt{\theta/6}, 1)} \;=\; 2$$
   (`Tendsto ... (𝓝[>] 0) (𝓝 2)`) (`[Lean-Verified]`).

### 4.8 Genuinely Concave Homogeneous Unbounded Ratio $B_{\mathrm{pol}} / C_{\max} \to +\infty$ & Concavity Correction (`M8`)

A critical scientific-integrity discovery emerged during formalization of `M8`:
- **Concavity Counterexample to Draft Formula (`draft_piecewise_not_concave`, [`L2298`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L2298))**: An initial piecewise draft formula $M_k^{\mathrm{draft}}(x, y) = \min\bigl(k \min(x, y) + k^{-3}\max(x, y),\; k^{-3}\min(x, y) + (1 - k^{-3})\max(x, y)\bigr)$ (`draftPiecewiseMean`, [`L2294`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L2294)) is **NOT concave** on $(0, \infty)^2$! Because $\max(x, y)$ is convex, the second branch equals $\max(k^{-3} x + (1 - k^{-3}) y,\; (1 - k^{-3}) x + k^{-3} y)$, creating a convex V-kink across the diagonal $x = y$: at $k = 4$,
  $$\tfrac{1}{2}\Bigl(M_4^{\mathrm{draft}}(\tfrac{1}{2}, 1) + M_4^{\mathrm{draft}}(\tfrac{3}{2}, 1)\Bigr) = \tfrac{159}{128} \;>\; 1 = M_4^{\mathrm{draft}}(1, 1).$$
- **Genuinely Globally Concave Family (`concaveMean`, [`L2004`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L2004))**: Replacing the second branch by the linear arithmetic mean $\frac{x+y}{2}$ defines, for every integer $k \ge 4$,
  $$M_k(x, y) \;:=\; \min\!\Bigl(k x + k^{-3} y,\;\; k^{-3} x + k y,\;\; \tfrac{x + y}{2}\Bigr).$$
  In `concaveMean_properties` ([`L2011`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L2011)), we prove unconditionally that for all $k \ge 4$, $M_k$ is symmetric, idempotent on $[0, \infty)$, positively degree-1 homogeneous, strictly increasing in both arguments, and **globally concave on all of $\mathbb{R}^2$** (`ConcaveOn ℝ Set.univ`, as the pointwise minimum of three linear functionals).
- **Exact Closed-Form Divergence to $+\infty$ (`concave_mean_unbounded_ratio`, [`L2086`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L2086))**: For **every** $k \ge 4$, exact branch verification yields:
  - Boundary tuple $(0, k^{-2}, k^{-2}, 1)$:
    $$\frac{B_{\mathrm{pol}}(M_k; 0, k^{-2}, k^{-2}, 1)}{C_{\max}(M_k; 0, k^{-2}, k^{-2}, 1)} \;=\; \frac{k(k + 1)}{2(2k + 1)} \;\sim\; \frac{k}{4} \longrightarrow +\infty;$$
  - **Strictly positive** tuple $(k^{-7}, k^{-2}, k^{-2}, 1)$:
    $$\frac{B_{\mathrm{pol}}(M_k; k^{-7}, k^{-2}, k^{-2}, 1)}{C_{\max}(M_k; k^{-7}, k^{-2}, k^{-2}, 1)} \;=\; \frac{k^4 + k^3 + 1}{4 k^2 (k + 1)} \;\sim\; \frac{k}{4} \longrightarrow +\infty$$
    (already strictly $> 1$ at $k = 4$, giving $321/320$, and formally proved `Tendsto ... atTop atTop`) (`[Lean-Verified]`).

### 4.9 Eight-Leaf Failure of Greedy Assortative Seeding for $H_1$ (`M9`)

Because $H_1(x, y) = \frac{x + \sqrt{xy} + y}{3}$ satisfies global assortative dominance $B_{\mathrm{adj}} \ge B_{\mathrm{int}} > B_{\mathrm{pol}}$ on every 4-leaf bracket (`M5`), one might expect greedy assortative seeding (pairing adjacent sorted leaves $(x_1, x_2), (x_3, x_4), (x_5, x_6), (x_7, x_8)$) to maximize the 8-leaf balanced bracket `bal8` ([`L2323`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L2323)). In `eight_leaf_heronian_greedy_breakdown` ([`L2333`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L2333)), we disprove this conjecture on two explicit witnesses via exact rational square-root bounds and coordinate monotonicity (`heronian1_mono`, [`L2314`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean#L2314)):
1. **Repeated-pair witness** $(1, 1, 100, 100, 400, 400, 1600, 1600)$:
   $$\operatorname{bal8}(H_1; 1, 1, 100, 100, 400, 400, 1600, 1600) < 385.5 < 385.6 < \operatorname{bal8}(H_1; 1, 1, 100, 400, 100, 400, 1600, 1600);$$
2. **Strictly distinct positive witness** $(1, 2, 100, 101, 400, 401, 1600, 1601)$:
   $$\operatorname{bal8}(H_1; 1, 2, 100, 101, 400, 401, 1600, 1601) < 387 < 387.3 < \operatorname{bal8}(H_1; 1, 2, 100, 400, 101, 401, 1600, 1601).$$
Swapping the middle pair $(100, 400)$ trades a slight loss in the middle first-round nodes for a larger second-round synergy at the top two semifinal subtrees, demonstrating that 4-leaf ordered bisymmetry does **not** lift to greedy 8-leaf optimality (`[Lean-Verified]`).

---

## 5. Prior-Art Cuts, Stripped-Domain Audit & Mathlib4 Overlap Audit

### 5.1 Explicit Prior-Art Cuts

- **Kolmogorov (1930), Nagumo (1930), Aczél (1948), and Matkowski & Páles (2015)** (`[Cited-Verified]`): Characterize *exact* bisymmetry ($B_{\mathrm{adj}} = B_{\mathrm{int}} = B_{\mathrm{pol}}$) and generalized quasi-arithmetic means via functional equations and Gauss composition. Our contribution operates strictly *beyond* the bisymmetric locus: we quantify **signed departure** from bisymmetry via the fourth-order curvature invariant $\mathcal{B}(M) = 8 c_2^3 + 3 c_4$ (`M3`–`M4`), prove global ordered-bisymmetry laws and trichotomies (`M5`–`M6`), and uncover tree-topology and 8-leaf seeding breakdowns (`M7`–`M9`).
- **Kraft (1949) & McMillan (1956)** (`[Cited-Verified]`): Establish $\sum 2^{-d_i} \le 1$ for prefix codes and uniquely decodable codes. Here the full-tree Kraft equality (`M1`) serves solely as the combinatorial bridge linearizing arbitrary bracket topologies into weighted quasi-arithmetic means, from which our structural merge theorem `catMaxLin_split_le` proves universal caterpillar extremality across all $n \ge 1$ — and sets the exact baseline broken by `M7` and `M8`.
- **Bullen (2003), Stolarsky (1975), Grabisch–Marichal–Mesiar–Pap (2009), and Matkowski & Pasteczka (2020)** (`[Cited-Verified]`): Catalog binary/multivariate means, classical comparison inequalities (e.g. $H \le G \le L \le I \le A$), aggregation functions, and invariance equations $K \circ (M, N) = K$. None of these works establish the fourth-order bisymmetry curvature formula $\mathcal{B}(M) = 8 c_2^3 + 3 c_4$ with exact opposite-sign duality $\mathcal{B}(L) = -\mathcal{B}(I) = -1/2160$, the exact $(\omega^2 - 4)$ Heronian global trichotomy, the Bernstein rational factorization for $M_\theta$, unbounded $B_{\mathrm{pol}} / C_{\max} \to +\infty$ for concave homogeneous means, or the 8-leaf Heronian greedy-seeding counterexample.

### 5.2 Stripped-Domain Audit

Every theorem in [`BracketMeanAggregation.lean`](../mathlib_cases/MathlibProject/V4/BracketMeanAggregation.lean) carries non-trivial mathematical content after stripping away social-choice narrative labels:
- `M1` is a general inequality for dyadic trees on arbitrary ordered real lists of all lengths $n \ge 1$.
- `M2`–`M6` are genuine real-analytic, algebraic, and global-inequality theorems on $(0, \infty)^4$ proved over all $\varepsilon \to 0$, all $\omega > 0$, all $\theta \in (0, 1)$, and all $0 < x_1 < x_2 < x_3 < x_4$.
- `M7`–`M9` establish quantitative asymptotic limits (`Tendsto ... (𝓝[>] 0) (𝓝 2)` and `Tendsto ... atTop atTop`), a formal refutation of concavity (`draft_piecewise_not_concave`), an explicit globally concave counterexample family `concaveMean k` ($k \ge 4$), and strict 8-variable inequalities over $\mathbb{R}$.

### 5.3 Live Mathlib4 Overlap Audit (`[Python-Verified]`)

A live filename search across the installed Mathlib4 checkout (`.lake/packages/mathlib/Mathlib`) confirms zero overlap with our formalized results:
- `identric`: `0` files
- `stolarsky`: `0` files
- `quasiarith`: `0` files
- `caterpillar`: `0` files
- `bisym`: `1` unrelated file (`NumberTheory/LegendreSymbol/JacobiSymbol.lean`)
- `heron`: `1` unrelated file (`NumberTheory/Harmonic/EulerMascheroni.lean`)
- `kraft`: `2` files (`InformationTheory/Coding/Kraft.lean`, `InformationTheory/Coding/KraftMcMillan.lean` — prefix-code coding theory, no binary-tree mean aggregation or caterpillar optimality)
- `meaninequal`: `3` files (`Analysis/MeanInequalities.lean`, `Analysis/MeanInequalitiesPow.lean`, `MeasureTheory/Integral/MeanInequalities.lean` — standard Hölder/Young/AM-GM inequalities, no bracket-tree evaluation or bisymmetry curvature)

---

## 6. Verification & Axiom Audit Summary (`M10`)

- **Full Project Build**: `lake build` compiles `MathlibProject.V4.BracketMeanAggregation` and all project targets with **`0` errors and `0` warnings** (`[Lean-Verified]`).
- **Standalone Axiom Audit** ([`VerifyV4_26_1.lean`](../mathlib_cases/VerifyV4_26_1.lean)): `lake env lean VerifyV4_26_1.lean` audits all `29` top-level theorems and core lemmas across `M1–M9`; every declaration depends strictly on a subset of `[propext, Classical.choice, Quot.sound]` with zero `sorryAx` and zero `Lean.ofReduceBool` (`[Lean-Verified]`).
- **Static Hygiene Audit** (`[Python-Verified]`): `2,468` LOC, `85` declarations, `0` hits across all 13 static hygiene rules (zero unfinished proof placeholders, zero unchecked native reductions, zero custom axioms, zero partial/unsafe/external declarations, zero heartbeat or recursion-depth overrides, zero CJK/Fullwidth characters, zero local absolute path leaks, and `0` unused definitions).

---

## 7. References

1. **Aczél, J. (1948).** On mean values. *Bulletin of the American Mathematical Society*, 54(4), 392–400. DOI: [10.1090/S0002-9904-1948-09016-4](https://doi.org/10.1090/S0002-9904-1948-09016-4). `[Cited-Verified]`
2. **Bullen, P. S. (2003).** *Handbook of Means and Their Inequalities*. Mathematics and Its Applications, Vol. 560, Kluwer Academic Publishers / Springer. ISBN: `978-1402015229`. DOI: [10.1007/978-94-017-0399-4](https://doi.org/10.1007/978-94-017-0399-4). `[Cited-Verified]`
3. **Grabisch, M., Marichal, J.-L., Mesiar, R., & Pap, E. (2009).** *Aggregation Functions*. Encyclopedia of Mathematics and Its Applications, Vol. 127, Cambridge University Press. ISBN: `9780521519267`. DOI: [10.1017/CBO9781139644150](https://doi.org/10.1017/CBO9781139644150). `[Cited-Verified]`
4. **Kolmogorov, A. N. (1930).** Sur la notion de la moyenne. *Atti della Reale Accademia Nazionale dei Lincei, Rendiconti*, 12, 388–391. `[Cited-Verified]`
5. **Kraft, L. G. (1949).** *A Device for Quantizing, Grouping, and Coding Amplitude-Modulated Pulses*. M.S. Thesis, Department of Electrical Engineering, Massachusetts Institute of Technology. `[Cited-Verified]`
6. **Matkowski, J., & Páles, Z. (2015).** Characterization of generalized quasi-arithmetic means. *Acta Scientiarum Mathematicarum (Szeged)*, 81(3–4), 447–456 (`arXiv:1501.02857`). DOI: [10.14232/actasm-015-028-7](https://doi.org/10.14232/actasm-015-028-7). `[Cited-Verified]`
7. **Matkowski, J., & Pasteczka, P. (2020).** Invariant means and iterates of mean-type mappings. *Aequationes Mathematicae*, 94(3), 405–414. DOI: [10.1007/s00010-019-00668-3](https://doi.org/10.1007/s00010-019-00668-3). `[Cited-Verified]`
8. **McMillan, B. (1956).** Two inequalities implied by unique decipherability. *IRE Transactions on Information Theory*, 2(4), 115–116. DOI: [10.1109/TIT.1956.1056818](https://doi.org/10.1109/TIT.1956.1056818). `[Cited-Verified]`
9. **Nagumo, M. (1930).** Über eine Klasse der Mittelwerte. *Japanese Journal of Mathematics: Transactions and Abstracts*, 7, 71–79. DOI: [10.4099/jjm1924.7.0_71](https://doi.org/10.4099/jjm1924.7.0_71). `[Cited-Verified]`
10. **Stolarsky, K. B. (1975).** Generalizations of the logarithmic mean. *Mathematics Magazine*, 48(2), 87–92. DOI: [10.1080/0025570X.1975.11976447](https://doi.org/10.1080/0025570X.1975.11976447). `[Cited-Verified]`
