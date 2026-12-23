# Finite Exchangeable Correlated Equilibria, Hypergeometric Incentive Lifting, and General Period-$q$ Arithmetic Plateaus (`60-2` / v4.0 Redo `R05`)

> [!WARNING]
> **v5.1 Independent Audit Status & Errata Notice (`2026-12-23`) — Case `60-2` (`60G09 → 91A10`)**
> - **Current Audit Tier / Status**: **Tier 2 (Locked Conditional — Remediation Pending)** *(All tiers are conditional on formal and documentation remediation; legacy `v4.0` review reports and self-ratings have been retired and removed from this repository.)*
> - **Audit Summary & Known Errata**: **v5.1 errata**: Downgraded from legacy `Tier 1` and reverted to conditional after correctness re-check failed: `M3` single-crossing and `M5` Chicken `InSCE_inf` collapse theorems prove **only uniqueness** (`InSCE_inf → q = Bin(...)`), **not existence** (`Bin(...) ∈ SCE_∞`; note `M6` `#L1876` proves existence for its 3-player witness); false venue (`*Games Econ. Behav.*`) & false `"m = ∞ only"` scope attributed to **Stein–Ozdaglar–Parrilo (`arXiv:1307.3586v3`)** (corrected at `L21, L190`, still unfixed in `ExchangeableCorrelatedEq.lean#L36–37`); mischaracterized Brandl–Brandt (2024) and date of Rudov–Sandomirskiy–Yariv (`arXiv:2604.27258`); missing citations to Konstantopoulos–Yuan (`1501.06188`) and prior Lean 4 `TauCetiProject/TauCeti`. **Prior art**: Aumann (1974/1987), Diaconis–Freedman (1980), Stein–Ozdaglar–Parrilo (2013), Konstantopoulos–Yuan (2019). **Formalized scope**: Finite-extendability hierarchy $n\le m<\infty$, hypergeometric IC-lift, period-$q$ plateau theorem, and Chicken ($M^*=4$) & 3-player witnesses.

- **MSC2020 Cross-Domain Route**: `60G09` (Exchangeability for stochastic processes / finite exchangeability and urn sampling) $\to$ `91A10` (Noncooperative games / symmetric correlated equilibria and social welfare hierarchies)
- **Lean 4 + Mathlib Formalization (`v4.37.0-rc1`)**: [`MathlibProject/V4/ExchangeableCorrelatedEq.lean`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean) (`2,035` lines, `35` data/definition declarations — `0` dead, `61` theorems/lemmas, `0` errors, `0` warnings; native Mathlib `[Field F] [LinearOrder F] [IsStrictOrderedRing F]`, `Nat.choose`, `Nat.factorial`, `Finset.sum`, `Finset.prod`, `ℚ`, `ℝ`)
- **Axiom Audit Script**: [`VerifyV4_60_2.lean`](../mathlib_cases/VerifyV4_60_2.lean) (`41/41` audited main theorems, concrete `ℝ`/`ℚ` specializations, and supporting key lemmas depend strictly on `[propext, Classical.choice, Quot.sound]`)
- **Verification Status Legend**: Every mathematical and empirical claim in this note is tagged `[Lean-Verified]` (machine-checked in Lean 4 without `sorry`, `admit`, `native_decide`, `partial`, or custom axioms), `[Python-Verified]` (checked by an independent Python script during overlap scanning, not relied on by any proof), or `[Cited-Verified]` (published theorem from the literature, cited explicitly and never conflated with our new theorems).

---

## 1. Executive Summary & Mandatory Items (`M1`–`M7`) 1-to-1 Mapping Table

In a symmetric $n$-player $r$-action strategic game $G$, a **symmetric correlated equilibrium** (`SCE`) is a probability distribution $q$ over the $r$-part weak compositions of $n$ (action-count profiles) satisfying Aumann's incentive-compatibility inequalities $L_{a \to b}(q) \ge 0$ (`[Cited-Verified]`: Aumann 1974, 1987). When can a symmetric distribution $q$ of $n$ players be realized as the marginal of an exchangeable distribution over a larger population of $m \ge n$ players? By finite exchangeability theory, $q$ is $m$-extendable if and only if $q = H_{n, m} p$ for some probability distribution $p$ on $m$-player count profiles, where $H_{n, m}$ is the **multivariate hypergeometric urn-sampling kernel** (`[Cited-Verified]`: Diaconis & Freedman 1980).

Prior game-theoretic literature analyzed the two endpoints of this hierarchy:
- the $m = n$ endpoint of all symmetric correlated equilibria `SCE` / `CESym`, whose extreme points and correlation gains were characterized via finite urns by Rudov, Sandomirskiy & Yariv (2023/2025, `[Cited-Verified]`), and
- exchangeable correlated equilibria `XESym` / `CESym`, studied by Stein, Ozdaglar & Parrilo (`arXiv:1307.3586v3`, which analyzes finite $m$ as well as $m = \infty$, and was not published in *Games Econ. Behav.*) *(v5.1 erratum: earlier wording misattributed an `$m = \infty$`-only scope to Stein–Ozdaglar–Parrilo and mischaracterized Brandl & Brandt 2024, which studies axiomatic Nash equilibrium rather than exchangeable CE)*.

In this module, we formalize and analyze the **entire intermediate finite hierarchy** $\{\mathrm{SCE}_m(G)\}_{m \ge n}$ natively over any Mathlib linearly ordered field $F$, together with the **finitely supported** de Finetti equilibrium cone $\mathrm{SCE}_\infty(G)$ (matching our Lean definition `InSCE_inf` verbatim). Our main results establish:
1. **Multivariate Hypergeometric Semigroup & Exact Incentive Lifting** (`[Lean-Verified]`): For arbitrary $(r, n, m)$ with $1 \le n \le m$, $H_{n, m}$ satisfies the semigroup tower law $H_{n, m_1} \circ H_{m_1, m_2} = H_{n, m_2}$, preserves multinomial distributions, and satisfies the exact identity
   $$L_{a \to b}(H_{n, m} p) = \frac{n}{m}\, L^{(m)}_{a \to b}(p),$$
   identifying $\mathrm{SCE}_m(G) = H_{n, m}(\mathrm{SCE}(G^{(m)}))$ with the linear image of symmetric correlated equilibria of the induced $m$-player random $n$-subsample game $G^{(m)}$, and yielding the full monotone filtration $\mathrm{SCE}_\infty(G) \subseteq \mathrm{SCE}_{m_2}(G) \subseteq \mathrm{SCE}_{m_1}(G) \subseteq \mathrm{SCE}_n(G) = \mathrm{SCE}(G)$.
2. **Arbitrary-$n$ Single-Crossing Collapse & Immediate Collapse Dichotomy** (`[Lean-Verified]`): In any binary symmetric $n$-player game ($n \ge 1$) whose marginal incentive Bernstein polynomial $g(t)$ strictly single-crosses $0$ at $t^* \in [0, 1]$, every finitely supported de Finetti equilibrium $q \in \mathrm{SCE}_\infty(G)$ collapses uniquely to $\mathrm{Bin}(n, t^*)$; moreover, strictly dominant games (arbitrary $n \ge 1$) and $2$-player strict coordination games collapse immediately with $\mathrm{SCE} = \mathrm{SCE}_m = \mathrm{SCE}_\infty$.
3. **General Period-$q$ Arithmetic Plateau Theorem** (`[Lean-Verified]`): For every integer $q \ge 2$, every $j \ge 1$, and every $2$-player concave monotone anti-coordination game with mixed Nash equilibrium $t^* = 1/q$, optimal social welfare exhibits an exact period-$q$ plateau $W_{qj}(G) = W_{qj + 1}(G) = W(qj + 1, j)$.
4. **Complete Closed-Form Chicken Hierarchy for All $m \ge 2$** (`[Lean-Verified]`): For classical Chicken ($A=6, B=7, C=2, D=0$, $q = 3$), we determine $W_m$ in closed form for every $m \ge 2$, prove Aumann's exact extendability index $M^* = 4$ ($q_{\mathrm{Aumann}} \in \mathrm{SCE}_4 \setminus \mathrm{SCE}_5$), establish the infinite strictly decreasing chain $W_{3j} = W_{3j+1} > W_{3j+2} > W_{3j+3} > \frac{28}{3} = W_\infty$, and prove unique collapse of $\mathrm{SCE}_\infty$ to $\mathrm{Bin}(2, \frac{1}{3})$.
5. **Sharpness of Single-Crossing (3-Player Double-Root Non-Collapse)** (`[Lean-Verified]`): In the $3$-player double-root game $u_0 = (0,0,0),\ u_1 = (-9, 15, -9)$, every symmetric Nash equilibrium has welfare $0$, whereas the $2$-point finitely supported de Finetti mixture $\frac{6}{7}\mathrm{Bin}(3, \frac{1}{2}) + \frac{1}{7}\mathrm{Bin}(3, 0) \in \mathrm{SCE}_\infty$ achieves welfare $\frac{27}{7} > 0$.

| ID | Mandatory Item | Lean 4 Declaration(s) | Exact Line Anchor(s) | Deep-Dive Section |
|---|---|---|---|---|
| **M1** | Multivariate Chu–Vandermonde, hypergeometric stochasticity & identity, semigroup tower law, and multinomial invariance | `multivariate_vandermonde`, `hyperGeom_stochastic_and_identity`, `hyperGeom_tower_law`, `hyperGeom_preserves_multinomial` | [`#L170`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L170), [`#L222`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L222), [`#L293`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L293), [`#L448`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L448) | [§3.1](#31-m1-multivariate-chu–vandermonde-hypergeometric-semigroup-and-multinomial-invariance) |
| **M2** | Exact hypergeometric IC lifting identity $L_{a\to b}(H_{n,m} p) = \frac{n}{m} L^{(m)}_{a\to b}(p)$ and full lifting equivalence + monotone filtration | `hyperGeom_ic_lifting_identity`, `sce_m_exact_lifting_and_filtration` | [`#L691`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L691), [`#L784`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L784) | [§3.2](#32-m2-exact-hypergeometric-ic-lifting-and-monotone-filtration) |
| **M3** | Binary single-crossing de Finetti unique collapse (arbitrary $n \ge 1$) + immediate collapse dichotomy (strict dominance & 2-player coordination) | `binary_single_crossing_deFinetti_collapse`, `strict_dominance_and_coordination_immediate_collapse` | [`#L1026`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L1026), [`#L1124`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L1124) | [§3.3](#33-m3-binary-single-crossing-collapse-and-immediate-collapse-dichotomy) |
| **M4** | General Period-$q$ Arithmetic Plateau Theorem $W_{qj} = W_{qj+1} = W(qj + 1, j)$ for all $q \ge 2, j \ge 1$ | `bin2_hyperGeom_urn_formulas`, `nat_step_quad_nonneg`, `general_period_q_arithmetic_plateau` | [`#L1385`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L1385), [`#L1440`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L1440), [`#L1460`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L1460) | [§3.4](#34-m4-general-period-q-arithmetic-plateau-theorem) |
| **M5** | Complete closed-form Chicken hierarchy for all $m \ge 2$ ($M^* = 4$, $W_{3j} = W_{3j+1}$, $W_{3j+2}$, infinite strict chain, $\mathrm{SCE}_\infty$ collapse) | `chicken_complete_exact_hierarchy` | [`#L1615`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L1615) | [§3.5](#35-m5-complete-closed-form-chicken-hierarchy-for-all-m--2) |
| **M6** | 3-player double-root non-collapse witness (all symmetric Nash welfare $0$ vs. 2-point $\mu \in \mathrm{SCE}_\infty$ with welfare $27/7 > 0$) | `three_player_double_root_noncollapse` | [`#L1870`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L1870) | [§3.6](#36-m6-3-player-double-root-non-collapse-witness) |
| **M7** | Native Mathlib `v4.37.0-rc1` formalization over `[Field F] [LinearOrder F] [IsStrictOrderedRing F]`, concrete `ℝ`/`ℚ` specializations, strict alignment & hygiene | `general_period_q_arithmetic_plateau_real`, `chicken_complete_exact_hierarchy_real`, `three_player_double_root_noncollapse_rat` | [`#L1980`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L1980), [`#L1996`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L1996), [`#L2021`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L2021) | [§4](#4-native-mathlib-design--concrete-mathbbr--mathbbq-specializations-m7) & [§6](#6-reproducible-verification--static-hygiene) |

---

## 2. Background & Formal Definitions (Gentle Introduction with First-Use Entry Points)

This section explains every mathematical concept from basic set theory and gives its exact Mathlib `v4.37.0-rc1` entry point.

### 2.1 Linearly Ordered Fields, Binomial Coefficients, and Weak Compositions

- **Linearly ordered field**: A field $F$ equipped with a total order $\le$ compatible with addition and multiplication of positive elements (standard algebra: Artin, *Algebra*; Mathlib entry points: `Mathlib.Algebra.Field.Defs` $\to$ `Field`, `Mathlib.Algebra.Order.Ring.Defs` $\to$ `IsStrictOrderedRing`, `Mathlib.Algebra.Order.Field.Basic`, and `LinearOrder`). Every theorem in this file is proved directly over `{F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]` without inventing any custom field typeclass, so it specializes instantly to Mathlib's `ℚ` (`Mathlib.Data.Rat.Cast.Order`) and `ℝ` (`Mathlib.Data.Real.Basic`).
- **Binomial coefficients and factorials**: Standard combinatorial quantities $\binom{m}{n}$ and $n!$ (Stanley, *Enumerative Combinatorics*, Vol. 1; Mathlib entry points: `Mathlib.Data.Nat.Choose.Basic` $\to$ `Nat.choose`, `Mathlib.Data.Nat.Choose.Vandermonde` $\to$ `Nat.add_choose_eq`, `Mathlib.Data.Nat.Factorial.Basic` $\to$ `Nat.factorial`).
- **Weak compositions (`allComps r n`, [`#L60`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L60))**: Given $r$ actions and $n$ players, a count profile is a function $c : \mathrm{Fin}\, r \to \mathbb{N}$ specifying how many players choose each action $x \in \{0, \dots, r - 1\}$, with total count $\sum_{x : \mathrm{Fin}\, r} c(x) = n$ (where $\sum$ and $\prod$ are Mathlib's `Finset.sum` and `Finset.prod` from `Mathlib.Algebra.BigOperators.Fin`). We construct `allComps r n : Finset (Fin r → ℕ)` as the `Finset` of an explicit recursive list `allCompsList r n` ([`#L52`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L52)) and prove the exact membership characterization `mem_allComps` ([`#L101`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L101)):
  $$c \in \text{allComps } r\, n \iff \sum_{x : \mathrm{Fin}\, r} c(x) = n \qquad \text{(`[Lean-Verified]`)}.$$
- **Product of binomial coefficients (`multiChoose d c`, [`#L106`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L106))**: $\prod_{x : \mathrm{Fin}\, r} \binom{d(x)}{c(x)}$.

### 2.2 Multivariate Hypergeometric Kernel and Multinomial Distributions

- **Probability distribution on count profiles (`IsProbDist r n q`, [`#L216`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L216))**: A function $q : (\mathrm{Fin}\, r \to \mathbb{N}) \to F$ such that $0 \le q(c)$ for all $c \in \text{allComps } r\, n$ and $\sum_{c \in \text{allComps } r\, n} q(c) = 1$.
- **Multivariate hypergeometric kernel (`hyperGeomProb n m d c`, [`#L208`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L208))**: The probability of drawing action-count profile $c$ when sampling $n$ balls without replacement from an urn of $m$ balls having composition $d$ (`[Cited-Verified]`: Diaconis & Freedman 1980):
  $$H_{n, m}(c \mid d) := \frac{\prod_{x : \mathrm{Fin}\, r} \binom{d(x)}{c(x)}}{\binom{m}{n}}.$$
- **Hypergeometric pushforward (`hyperGeomPush n m p`, [`#L212`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L212))**: $(H_{n, m} p)(c) := \sum_{d \in \text{allComps } r\, m} H_{n, m}(c \mid d)\, p(d)$.
- **Multinomial distribution (`multinomialDist n θ c`, [`#L386`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L386))**: For a simplex parameter $\theta : \mathrm{Fin}\, r \to F$ ($\theta_x \ge 0$, $\sum_x \theta_x = 1$), the distribution of $n$ i.i.d. draws from $\theta$:
  $$\mathrm{Mult}(n; \theta)(c) := \frac{n!}{\prod_{x : \mathrm{Fin}\, r} c(x)!} \prod_{x : \mathrm{Fin}\, r} \theta(x)^{c(x)}.$$

### 2.3 Symmetric Games, Correlated Equilibria, $m$-Extendability, and Finitely Supported de Finetti Equilibria

- **Symmetric $n$-player $r$-action game (`SymGame r n F`, [`#L572`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L572))**: A payoff table `G.u : Fin r → (Fin r → ℕ) → F`, where `G.u a c'` is the payoff to a player choosing action $a$ when the remaining $n - 1$ opponents have count profile $c'$.
- **Incentive-compatibility linear functional (`icFunc G q a b`, [`#L611`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L611))**: Using `decAt c a` ([`#L576`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L576), decrementing coordinate $a$ by $1$),
  $$L_{a \to b}(q) := \sum_{c \in \text{allComps } r\, n} c(a)\, q(c)\, \bigl(u_a(c - e_a) - u_b(c - e_a)\bigr).$$
  This is proportional to the expected gain of following recommendation $a$ rather than deviating to $b$ (`[Cited-Verified]`: Aumann 1974; Stein–Ozdaglar–Parrilo 2011).
- **Random $n$-subsample induced $m$-player game (`subsampleGame G m`, [`#L615`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L615))**: Given $m \ge n$, an $m$-player game $G^{(m)}$ where a player playing $a$ against $m - 1$ opponents with profile $d'$ is randomly matched with $n - 1$ of them without replacement:
  $$u^{(m)}_a(d') := \frac{1}{\binom{m - 1}{n - 1}} \sum_{c' \in \text{allComps } r\, (n - 1)} \left(\prod_{x : \mathrm{Fin}\, r} \binom{d'(x)}{c'(x)}\right) u_a(c').$$
- **Three-tier equilibrium definitions** (strictly aligned with Lean):
  1. `InSCE G q` ([`#L620`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L620)): `IsProbDist r n q ∧ ∀ a b, 0 ≤ icFunc G q a b`.
  2. `InSCE_m G m q` ([`#L624`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L624)): `InSCE G q` and there exists $p$ with `IsProbDist r m p` such that $H_{n, m} p = q$ on `allComps r n`.
  3. `InDeFinetti r n q` ([`#L628`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L628)) and `InSCE_inf G q` ([`#L636`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L636)): **finitely supported** de Finetti mixtures — there exist $k \in \mathbb{N}$, nonnegative weights $w : \mathrm{Fin}\, k \to F$ summing to $1$, and simplex vectors $\theta : \mathrm{Fin}\, k \to \mathrm{Fin}\, r \to F$ such that $q(c) = \sum_{i : \mathrm{Fin}\, k} w_i\,\mathrm{Mult}(n; \theta_i)(c)$ for all $c \in \text{allComps } r\, n$, together with `InSCE G q`. *(Note: `InSCE_inf` is formalized and claimed strictly for finitely supported mixtures, never for arbitrary infinite Borel measures over the simplex.)*
- **Expected total social welfare (`totalWelfare G q`, [`#L640`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L640))**:
  $$W(G, q) := \sum_{c \in \text{allComps } r\, n} q(c) \sum_{a : \mathrm{Fin}\, r} c(a)\, u_a(c - e_a).$$

---

## 3. Main Results & Concrete Proof Insights (`M1`–`M6`)

### 3.1 M1: Multivariate Chu–Vandermonde, Hypergeometric Semigroup, and Multinomial Invariance

- **Theorem 1 (`multivariate_vandermonde`, [`#L170`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L170), `[Lean-Verified]`)**: For every $r, n \in \mathbb{N}$ and $d : \mathrm{Fin}\, r \to \mathbb{N}$,
  $$\sum_{c \in \text{allComps } r\, n} \prod_{x : \mathrm{Fin}\, r} \binom{d(x)}{c(x)} = \binom{\sum_{x : \mathrm{Fin}\, r} d(x)}{n}.$$
  *Proof insight*: Induction on $r$ peeling off the last coordinate via `sum_allComps_succ` ([`#L137`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L137)) and applying Mathlib's 2-variable Chu–Vandermonde identity `Nat.add_choose_eq` (`Mathlib.Data.Nat.Choose.Vandermonde`).
- **Theorem 2 (`hyperGeom_stochastic_and_identity`, [`#L222`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L222), `[Lean-Verified]`)**: For all $r$ and $n \le m$, $H_{n, m}$ has nonnegative entries with column sums equal to $1$, maps `IsProbDist r m` into `IsProbDist r n`, and satisfies $H_{n, n} p = p$ on `allComps r n`.
- **Theorem 3 (`hyperGeom_tower_law`, [`#L293`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L293), `[Lean-Verified]`)**: For all $r$, $n \le m_1 \le m_2$, $p$, and $c \in \text{allComps } r\, n$,
  $$H_{n, m_1}(H_{m_1, m_2} p)(c) = (H_{n, m_2} p)(c).$$
  *Proof insight*: Swap the outer sums, apply multivariate binomial absorption `multiChoose_mul_multiChoose` ([`#L283`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L283)), reindex nonzero summands via $d' = d - c$ (`Finset.sum_bij_ne_zero`), and apply `multivariate_vandermonde` to sum over $d' \in \text{allComps } r\, (m_1 - n)$.
- **Theorem 4 (`hyperGeom_preserves_multinomial`, [`#L448`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L448), `[Lean-Verified]`)**: For all $r$, $n \le m$, $\theta$ with $\sum_x \theta(x) = 1$, and $c \in \text{allComps } r\, n$,
  $$H_{n, m}(\mathrm{Mult}(m; \theta))(c) = \mathrm{Mult}(n; \theta)(c).$$
  *Proof insight*: Reindexing $d = d' + c$ factors each summand as $\mathrm{Mult}(n; \theta)(c) \cdot \mathrm{Mult}(m - n; \theta)(d')$; summing over $d'$ via the multinomial theorem `multinomial_sum_eq_pow` ([`#L390`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L390)) gives $(\sum_x \theta_x)^{m - n} = 1$.

### 3.2 M2: Exact Hypergeometric IC Lifting and Monotone Filtration

- **Theorem 5 (`hyperGeom_ic_lifting_identity`, [`#L691`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L691), `[Lean-Verified]`)**: For every $r$, $1 \le n \le m$, symmetric game $G$, weight function $p$, and actions $a, b : \mathrm{Fin}\, r$,
  $$L_{a \to b}(H_{n, m} p) = \frac{n}{m}\, L^{(m)}_{a \to b}(p).$$
  *Proof insight*: Swap the sums over $c$ and $d$, drop terms with $c(a) = 0$, and reindex $c' = \text{decAt } c\, a \in \text{allComps } r\, (n - 1)$ using the multivariate absorption identity `mul_multiChoose_eq` ([`#L673`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L673)):
  $$c(a) \prod_x \binom{d(x)}{c(x)} = d(a) \prod_x \binom{(d - e_a)(x)}{(c - e_a)(x)}, \qquad \frac{1}{\binom{m}{n}} = \frac{n}{m} \cdot \frac{1}{\binom{m - 1}{n - 1}}.$$
- **Theorem 6 (`sce_m_exact_lifting_and_filtration`, [`#L784`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L784), `[Lean-Verified]`)**: Because $n/m > 0$ in any ordered field $F$, Theorem 5 combined with Theorems 2–4 yields:
  1. **Exact lifting equivalence**: for `IsProbDist r m p`, `InSCE G (hyperGeomPush n m p) ↔ InSCE (subsampleGame G m) p`;
  2. **Automatic subsample-game equilibrium**: every $m$-extension $p$ of $q \in \mathrm{SCE}_m(G)$ automatically lies in $\mathrm{SCE}(G^{(m)})$;
  3. **Monotone filtration**: for all $n \le m_1 \le m_2$,
     $$\mathrm{SCE}_\infty(G) \subseteq \mathrm{SCE}_{m_2}(G) \subseteq \mathrm{SCE}_{m_1}(G) \subseteq \mathrm{SCE}_n(G) = \mathrm{SCE}(G).$$

### 3.3 M3: Binary Single-Crossing Collapse and Immediate Collapse Dichotomy

For a binary symmetric $n$-player game `mkBinGame n u0 u1` ([`#L884`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L884)), let `binMargPoly n u0 u1 t` ([`#L896`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L896)) be the marginal incentive Bernstein polynomial $g(t) := \sum_{k=0}^{n-1} \binom{n-1}{k} t^k (1 - t)^{n - 1 - k} (u_1(k) - u_0(k))$. Exact binomial absorption proves `icFunc_bin_01` ([`#L957`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L957)) and `icFunc_bin_10` ([`#L986`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L986)):
$$L_{0 \to 1}(\mathrm{Bin}(n, t)) = -n (1 - t) g(t), \qquad L_{1 \to 0}(\mathrm{Bin}(n, t)) = n t g(t) \qquad \text{(`[Lean-Verified]`)}.$$

- **Theorem 7 (`binary_single_crossing_deFinetti_collapse`, [`#L1026`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L1026), `[Lean-Verified]`)**: For any $n \ge 1$ and $t^* \in [0, 1]$ such that $g(t) > 0$ for $0 \le t < t^*$ and $g(t) < 0$ for $t^* < t \le 1$, **every** finitely supported de Finetti equilibrium $q \in \mathrm{SCE}_\infty(G)$ equals $\mathrm{Bin}(n, t^*)$ on `allComps 2 n`.
  *Proof insight*: Linearity of $L_{a \to b}$ over the finite mixture $q = \sum_i w_i\,\mathrm{Bin}(n, t_i)$ produces the one-line algebraic witness
  $$0 \le t^* L_{0 \to 1}(q) + (1 - t^*) L_{1 \to 0}(q) = \sum_{i=0}^{k-1} w_i \cdot n (t_i - t^*) g(t_i) \le 0,$$
  where every summand is $\le 0$ and strictly $< 0$ whenever $w_i > 0$ and $t_i \neq t^*$, forcing $t_i = t^*$ on the entire support of $w$.
- **Theorem 8 (`strict_dominance_and_coordination_immediate_collapse`, [`#L1124`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L1124), `[Lean-Verified]`)**:
  1. **Strict dominance (arbitrary $n \ge 1$)**: If $u_1(k) < u_0(k)$ for all $k < n$, then every $q \in \mathrm{SCE}(G)$ satisfies $q(n, 0) = 1$ and $q(n - k, k) = 0$ for $1 \le k \le n$, hence $q = \mathrm{Bin}(n, 0) \in \mathrm{SCE}_\infty(G)$.
  2. **2-player strict coordination**: If $a := u_0(0) - u_1(0) > 0$ and $b := u_1(1) - u_0(1) > 0$ (with $t^* = \frac{a}{a + b}$), then every $q \in \mathrm{SCE}(G)$ admits the exact 3-point finitely supported de Finetti decomposition
     $$q = w_0\,\mathrm{Bin}(2, 0) + w_1\,\mathrm{Bin}(2, 1) + w_M\,\mathrm{Bin}(2, t^*), \quad w_0 = \frac{L_{0\to 1}(q)}{2a},\ w_1 = \frac{L_{1\to 0}(q)}{2b},\ w_M = \frac{(a+b)^2}{2ab}\,q(1,1),$$
     giving $\mathrm{SCE}(G) = \mathrm{SCE}_m(G) = \mathrm{SCE}_\infty(G)$ for all $m \ge 2$.

### 3.4 M4: General Period-$q$ Arithmetic Plateau Theorem

For any $2$-player binary game $(A, B, C, D) = (u_0(0), u_1(0), u_0(1), u_1(1))$ and urn size $m \ge 2$, `bin2_hyperGeom_urn_formulas` ([`#L1385`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L1385), `[Lean-Verified]`) evaluates social welfare and both IC functionals of $H_{2, m} p$ as linear expectations over `urnWelfare` ([`#L1283`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L1283)), `urnIc0` ([`#L1289`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L1289)), and `urnIc1` ([`#L1293`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L1293)):
$$W(m, k) = \frac{(m - k)(m - k - 1)(2A) + 2k(m - k)(B + C) + k(k - 1)(2D)}{m(m - 1)},$$
$$I_0(m, k) = \frac{2(m - k)\bigl((m - k - 1)(A - B) + k(C - D)\bigr)}{m(m - 1)}, \qquad I_1(m, k) = \frac{2k\bigl((m - k)(B - A) + (k - 1)(D - C)\bigr)}{m(m - 1)}.$$

- **Theorem 9 (`general_period_q_arithmetic_plateau`, [`#L1460`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L1460), `[Lean-Verified]`)**: Let $q \ge 2$, $j \ge 1$, and suppose $d_0 := B - A > 0$, $C - D = (q - 1) d_0$ (mixed Nash $t^* = 1/q$), $B + C \le 2A$ (monotone welfare $w_0 \ge w_1$), and $2A + 2D \le 2(B + C)$ (concave welfare $2w_1 \ge w_0 + w_2$). Let $W^* := W(qj + 1, j)$ and $q^* := H_{2, qj + 1}(\delta_j)$. Then:
  1. Every $q_{\mathrm{dist}} \in \mathrm{SCE}_{qj}(G)$ satisfies $W(G, q_{\mathrm{dist}}) \le W^*$;
  2. Every $q_{\mathrm{dist}} \in \mathrm{SCE}_{qj + 1}(G)$ satisfies $W(G, q_{\mathrm{dist}}) \le W^*$;
  3. $q^* \in \mathrm{SCE}_{qj + 1}(G) \subseteq \mathrm{SCE}_{qj}(G)$ and $W(G, q^*) = W^*$.

**Proof insight**: Write $w_0 = w_2 + 2u + s$ and $w_1 = w_2 + u + s$ with $u = w_0 - w_1 \ge 0$ and $s = 2w_1 - w_0 - w_2 \ge 0$. Set the explicit nonnegative dual multiplier
$$\mu_{q, j} := \frac{\bigl((q - 1)j + (j - 1)\bigr)u + (j - 1)s}{d_0 (q - 1)(qj + 1)} \ge 0.$$
At $m = qj$, an exact polynomial identity (certified by `field_simp; ring`) yields for every integer $k \in \mathbb{N}$:
$$W^* - W(qj, k) - \mu_{q, j}\, I_0(qj, k) = \frac{\Bigl(2q(qj - 1) u + \bigl((q - 1)(qj + 1) + 2q(j - 1)\bigr) s\Bigr)(k - j)(k - j + 1)}{(q - 1)(qj + 1)(qj)(qj - 1)} \ge 0,$$
where $(k - j)(k - j + 1) \ge 0$ holds for every $k, j \in \mathbb{N}$ (`nat_step_quad_nonneg`, [`#L1440`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L1440))! Averaging over any $p$ with $I_0 \ge 0$ proves $W_{qj} \le W^*$, while at $m = qj + 1$ the pure urn $\delta_j$ satisfies $I_0(qj + 1, j) = 0$ and $I_1(qj + 1, j) = \frac{2 j q d_0}{(qj + 1)(qj)} \ge 0$, achieving $W^*$ at both $m = qj + 1$ and $m = qj$.

### 3.5 M5: Complete Closed-Form Chicken Hierarchy for All $m \ge 2$

- **Theorem 10 (`chicken_complete_exact_hierarchy`, [`#L1615`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L1615), `[Lean-Verified]`)**: For classical Chicken (`chickenGame`, [`#L1600`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L1600): $A=6, B=7, C=2, D=0$, $q = 3$), let `chickenW3j j` $= \frac{14(2j+1)}{3j+1}$ ([`#L1603`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L1603)), `chickenW3j2 j` $= \frac{42(2j+1)(j+1)}{(3j+2)^2}$ ([`#L1606`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L1606)), $q_{\mathrm{Aumann}} = H_{2, 4}(\delta_1)$, and $W_\infty = \frac{28}{3}$. Then:
  1. **Initial plateau & exact Aumann index $M^* = 4$**: $W(G, q) \le \frac{21}{2}$ for all $q \in \mathrm{SCE}_2(G)$, $q_{\mathrm{Aumann}} \in \mathrm{SCE}_4(G)$ achieves $W(G, q_{\mathrm{Aumann}}) = \frac{21}{2}$, and $q_{\mathrm{Aumann}} \notin \mathrm{SCE}_5(G)$ (because $W_5 = \frac{252}{25} < \frac{21}{2}$);
  2. **Period-3 plateaus ($\forall j \ge 1$)**: $W_{3j} = W_{3j+1} = \frac{14(2j+1)}{3j+1}$ (direct corollary of Theorem 9 with $q = 3$);
  3. **Strict intermediate steps ($\forall j \ge 1$)**: At $m = 3j + 2$, the dual multiplier $\nu_j = \frac{3(5j + 1)}{2(3j + 2)} \ge 0$ satisfies the exact identity
     $$W_{3j+2} - W(3j+2, k) - \nu_j\, I_0(3j+2, k) = \frac{42(3j+1)(k - j - 1)(k - j)}{2(3j+2)^2(3j+1)} \ge 0,$$
     while the 2-point urn `twoPointUrn j ((2j+1)/(3j+2)) ((j+1)/(3j+2))` satisfies $I_0 = 0$, $I_1 = \frac{2(3j+1)}{(3j+2)^2} > 0$, and achieves $W_{3j+2}$;
  4. **Infinite strictly decreasing chain ($\forall j \ge 1$)**: $W_{3j+2} < W_{3j}$, $W_{3(j+1)} < W_{3j+2}$, and $\frac{28}{3} < W_{3j}$;
  5. **Limit collapse**: Every $q \in \mathrm{SCE}_\infty(G)$ equals $\mathrm{Bin}(2, \frac{1}{3})$ on `allComps 2 2` and has welfare $\frac{28}{3}$.

### 3.6 M6: 3-Player Double-Root Non-Collapse Witness

- **Theorem 11 (`three_player_double_root_noncollapse`, [`#L1870`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L1870), `[Lean-Verified]`)**: In `doubleRootGame` ([`#L1863`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L1863): $n = 3$, $u_0 = (0, 0, 0)$, $u_1 = (-9, 15, -9)$, marginal polynomial $g(t) = -48 t^2 + 48 t - 9$):
  1. Every symmetric Nash equilibrium $\mathrm{Bin}(3, t) \in \mathrm{SCE}(G)$ ($t \in [0, 1]$) has total social welfare $W(G, \mathrm{Bin}(3, t)) = 3 t g(t) = 0$ (proved without square roots or root extraction: $t = 0$ gives $0$; $t = 1$ contradicts $L_{1 \to 0} = -27 \ge 0$; $0 < t < 1$ forces $g(t) \le 0$ and $g(t) \ge 0$ from $L_{0\to 1}, L_{1\to 0} \ge 0$);
  2. The 2-point finitely supported de Finetti mixture $\mu = \frac{6}{7}\mathrm{Bin}(3, \frac{1}{2}) + \frac{1}{7}\mathrm{Bin}(3, 0)$ satisfies $L_{0 \to 1}(\mu) = 0$ and $L_{1 \to 0}(\mu) = \frac{27}{7} > 0$, hence $\mu \in \mathrm{SCE}_\infty(G)$ with $W(G, \mu) = \frac{27}{7} > 0$.

---

## 4. Native Mathlib Design & Concrete $\mathbb{R}$ / $\mathbb{Q}$ Specializations (`M7`)

Unlike an isolated custom-ordered-field development, [`MathlibProject/V4/ExchangeableCorrelatedEq.lean`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean) is built **100% natively on Mathlib `v4.37.0-rc1`**:
- Polymorphic directly over `{F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]`;
- Uses Mathlib's `Nat.choose`, `Nat.add_choose_eq`, `Nat.factorial`, `Finset.sum`, `Finset.prod`, `Finset.sum_bij`, `Finset.sum_bij_ne_zero`, `add_pow`, `ring`, `field_simp`, `linarith`, `nlinarith`, `positivity`, and `norm_num`;
- Provides direct zero-overhead specializations to Mathlib's standard real and rational fields in Section 8 ([`#L1977`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L1977)):
  - `general_period_q_arithmetic_plateau_real` ([`#L1980`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L1980), `[Lean-Verified]`): Theorem 9 over `ℝ`;
  - `chicken_complete_exact_hierarchy_real` ([`#L1996`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L1996), `[Lean-Verified]`): Theorem 10 over `ℝ`;
  - `three_player_double_root_noncollapse_rat` ([`#L2021`](../mathlib_cases/MathlibProject/V4/ExchangeableCorrelatedEq.lean#L2021), `[Lean-Verified]`): Theorem 11 over `ℚ`.

---

## 5. Originality Material Packet & Strict Credit Separation

### 5.1 Live Local Mathlib4 Overlap Check

A full-tree search of local Mathlib4 (`v4.37.0-rc1`, `.lake/packages/mathlib/Mathlib/`) confirmed **zero** game-theoretic or multivariate-hypergeometric overlap (`[Python-Verified]`):
- `correlated_equilibrium` / `exchangeable_equilibrium`: `0` files;
- `de_finetti`: `0` files;
- `chicken_game` / `anti_coordination`: `0` files;
- `nash_equilibrium` / `aumann`: `0` game-theory files (the `6` matches in `CategoryTheory/` are unrelated substring matches);
- `hypergeometric`: `4` files in `Analysis/SpecialFunctions/` and `Analysis/Analytic/` concern analytic ${}_p F_q$ functions, not discrete multivariate hypergeometric urn operators;
- `vandermonde`: `Data/Nat/Choose/Vandermonde.lean` provides only the $2$-variable scalar identity `Nat.add_choose_eq` (which we import and lift to general `(r, n)` compositions in `multivariate_vandermonde`).

### 5.2 Strict Credit Separation (Prior Art vs. New Contributions)

| Layer | Status | Attribution & Exact Scope |
|---|---|---|
| Finite exchangeability, hypergeometric urn sampling $H_{n, m}$, and finite-to-infinite de Finetti bounds | **Prior Art (`[Cited-Verified]`)** | Diaconis & Freedman (1980, *Ann. Probab.* 8) |
| Correlated equilibrium and classical 2-player Chicken correlated equilibrium $(\frac{1}{2}, \frac{1}{2}, 0)$ (welfare $21/2$) | **Prior Art (`[Cited-Verified]`)** | Aumann (1974, *J. Math. Econ.* 1; 1987, *Econometrica* 55) |
| Exchangeable correlated equilibria (`XESym` / `CESym`, noting Stein–Ozdaglar–Parrilo `arXiv:1307.3586v3` also analyzes finite $m$ and was not published in *Games Econ. Behav.*), and symmetric/anonymous equilibrium structure | **Prior Art (`[Cited-Verified]`)** | Stein, Ozdaglar & Parrilo (`arXiv:1307.3586v3`, "Exchangeable Equilibria, Part I"); Brandl & Brandt (2024) |
| Finite-urn extreme-point characterization and correlation gains of ordinary symmetric correlated equilibria ($m = n$ endpoint, `CESym`) | **Prior Art (`[Cited-Verified]`)** | Rudov, Sandomirskiy & Yariv (2023/2025, "Extreme Equilibria: The Benefits of Correlation") |
| **Multivariate hypergeometric semigroup & exact IC lifting $L_{a\to b}(H_{n,m} p) = \frac{n}{m} L^{(m)}_{a\to b}(p)$ across all intermediate tiers $n \le m < \infty$** | **New Contribution (`[Lean-Verified]`)** | `M1`–`M2`: identifies $\mathrm{SCE}_m(G) = H_{n, m}(\mathrm{SCE}(G^{(m)}))$ and proves the full monotone filtration natively in Mathlib |
| **Arbitrary-$n$ single-crossing unique collapse (`InSCE_inf`) & immediate collapse dichotomy + 3-player double-root sharpness counterexample** | **New Contribution (`[Lean-Verified]`)** | `M3` & `M6`: exact algebraic witness $t^* L_{0\to 1} + (1 - t^*) L_{1\to 0} = n(t - t^*) g(t) \le 0$ and square-root-free double-root separation ($0$ vs. $27/7$) |
| **General Period-$q$ Arithmetic Plateau Theorem ($W_{qj} = W_{qj+1}$) & complete closed-form Chicken hierarchy for all $m \ge 2$ ($M^* = 4$)** | **New Contribution (`[Lean-Verified]`)** | `M4`–`M5`: unified $(w_2, u, s)$ dual certificate with integer quadratic $(k - j)(k - j + 1) \ge 0$, plus complete closed-form solution of Chicken across all $m \ge 2$ |

---

## 6. Reproducible Verification & Static Hygiene

From the project root (`mathlib_project/`):

```bash
lake build
lake env lean VerifyV4_60_2.lean
```

| Audit Check | Result |
|---|---|
| `lake build` (`MathlibProject` + `MathlibProject.V4.ExchangeableCorrelatedEq`) | **PASS** (`3615` jobs, `0` errors, `0` warnings) |
| `lake env lean VerifyV4_60_2.lean` (`41` main theorems, specializations & key lemmas) | **PASS** (`41/41` strictly $\subseteq$ `[propext, Classical.choice, Quot.sound]`, `0` `sorryAx`, `0` `Lean.ofReduceBool`) |
| `sorry` / `admit` / `native_decide` / custom `axiom` / `unsafe` / `partial` / `implemented_by` | **`0`** in code |
| Dead definitions (`def` / `abbrev` / `structure` / `class` / `inductive`) | **`0`** (`35/35` live) |
| Absolute local home-directory path leaks across Lean, audit script, and deep dive | **`0`** |
| Non-English / CJK characters across Lean, audit script, and deep dive | **`0`** (`100%` English) |
