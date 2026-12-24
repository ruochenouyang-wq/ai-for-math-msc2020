# Case `60-1` (`60J10 + 60E15 → 06A07`): Positive Association, Eventual Stochastic Monotonicity of Reversible Markov Chains, and Poset Obstructions

> [!WARNING]
> **v5.1 Independent Audit Status & Errata Notice (`2026-12-23`) — Case `60-1` (`60J10 + 60E15 → 06A07`)**
> - **Current Audit Tier / Status**: **Provisional Tier 2 (Remediation Pending)** *(All tiers are conditional on formal and documentation remediation; legacy `v4.0` review reports and self-ratings have been retired and removed from this repository.)*
> - **Audit Summary & Known Errata**: **v5.1 errata**: Downgraded from legacy `Tier 1`; four working-branch citation title/scope errors (Guerry 2022, Vagenende–Verbeken–Guerry `2502.01314`, Kasigwa–Tsatsomeros 2017, Glück–Hölz `2303.07809v2`) corrected in note; missing prior-art citations to Daley (1968), Holley (1974), Daykin (1977), Graham (1983), and Noutsos (2006); formal correctness remediation pending. **Prior art**: Harris (1960), Daley (1968), Vandergraft (1968), FKG (1971), Keilson–Kester (1977), Kamae–Krengel–O'Brien (1977), Lindqvist (1987/1988), Fill–Machida (2001), Noutsos (2006), Noutsos–Tsatsomeros (2008). **Formalized scope**: Positive association $\iff$ universal eventual stochastic monotonicity on non-antichain posets, $C_3$ semigroup $\langle 2,5\rangle$, and $M_3/N_5/M_3\oplus 1$ witnesses.

- **v4.0 Campaign Slot**: `R06` (Even Track)
- **MSC2020 Classification**: `60J10` (Markov chains with discrete parameter) + `60E15` (Inequalities; stochastic orderings) $\to$ `06A07` (Combinatorics of partially ordered sets)
- **Lean 4 / Mathlib Module**: `MathlibEven/V4/EventualStochMonotonePA.lean` (`leanprover/lean4:v4.37.0-rc1`, Mathlib `v4.37.0-rc1`, 1,954 lines, 71 live declarations: 11 main theorems, 20 supporting lemmas, 40 definitions)
- **Axiom Verification Harness**: `VerifyV4_60_1.lean` (auditing `#print axioms` on all 31/31 theorem and lemma declarations; 100% strictly within `[propext, Classical.choice, Quot.sound]`)
- **Build & Hygiene Status**: `lake build MathlibEven` completed with exit code `0`, `0` errors, `0` warnings, `0` `sorry`/`admit`/`native_decide`/custom `axiom`/`unsafe`, `0` dead definitions
- **Tier**: Provisional Tier 2 (Remediation Pending) (see v5.1 Audit Notice above)

---

## 1. Executive Summary & Core Mathematical Narrative

Given a finite partially ordered set (poset) $(X, \le)$ and a full-support probability distribution $\pi$ on $X$, when does every $\pi$-reversible Markov chain $M$ with a simple, strictly increasing positive subdominant eigenmode eventually preserve the stochastic order on $(X, \le)$—meaning that there exists a threshold $k_0 \ge 1$ such that $M^k$ is stochastically monotone for all $k \ge k_0$?

Classical stochastic-monotonicity theory (Keilson–Kester 1977; Kamae–Krengel–O'Brien 1977; Lindqvist 1987, 1988; Fill–Machida 2001) studies **one-step** stochastic monotonicity ($k = 1$), whereas classical correlation-inequality theory (Harris 1960; Esary–Proschan–Walkup 1967; Fortuin–Kasteleyn–Ginibre 1971; Kemperman 1977) studies **positive association** (PA) of a probability measure $\pi$ on $(X, \le)$, most often through the sufficient FKG lattice condition on finite distributive lattices.

This formalization establishes an **exact biconditional bridge** between these two theories `[Lean-Verified]`:

> **Main Exact Characterization (`eventual_monotonicity_iff_pa`, `L784`) `[Lean-Verified]`**:
> Let $(X, P)$ be any finite non-antichain poset (`Fin n`, $n \ge 1$, with at least one strict relation $x < y$), let $F$ be any Archimedean linearly ordered field (`[Field F] [LinearOrder F] [IsStrictOrderedRing F] [Archimedean F]`), and let $\pi : \text{Fin } n \to F$ be a full-support probability distribution. Then:
> $$\mathrm{IsPA}(P, \pi) \iff \forall M \in \mathrm{Mat}_n(F),\; \text{stochastic, } \pi\text{-reversible, with } \mathrm{HasSubdominantMode}(P, M, \pi),\; \exists k_0 \ge 1,\; \forall k \ge k_0,\; \mathrm{IsStochMonotone}(P, M^k).$$

Beyond the abstract biconditional over arbitrary Archimedean linearly ordered fields, the unified Mathlib module delivers six tightly coupled structural results, all machine-checked with zero non-standard axioms `[Lean-Verified]`:

1. **Real Spectral-Theorem Bridge (`reversible_real_spectral_hasSubdominantMode`, `L1037`) `[Lean-Verified]`**: Connects Mathlib's `Matrix.IsHermitian.spectral_theorem` directly to `HasSubdominantMode` over $\mathbb{R}$. For any real full-support $\pi$-reversible matrix $M$, the similarity-symmetrized matrix $S_{ij} = \sqrt{\pi_i}\, M_{ij} / \sqrt{\pi_j}$ is Hermitian; whenever its orthonormal eigenbasis (`hS.eigenvectorBasis`) has stationary mode $\mu_{r_0} = 1$ with $u_{r_0}(i) = \sqrt{\pi_i}$, a simple positive subdominant mode $0 < \mu_{r_1} < 1$ separated by $|\mu_r| \le \rho < \mu_{r_1}$ for $r \notin \{r_0, r_1\}$, and a strictly increasing rescaled eigenvector $v_2(i) = u_{r_1}(i)/\sqrt{\pi_i}$, the chain automatically satisfies `HasSubdominantMode P M pi`.
2. **Monotone Cone Geometry & Numerical Semigroup Structure (`monotone_upset_decomp_and_pa_iff_upset_pa`, `L257`; `monotone_powers_semigroup`, `L425`) `[Lean-Verified]`**: Every monotone function on a finite poset decomposes as a constant plus a positive linear combination of upset indicators; PA is equivalent to upset-PA; stochastic monotonicity is equivalent to preserving all monotone functions; and the set of monotone powers $\mathcal{M}(M) = \{k \ge 1 : \mathrm{IsStochMonotone}(P, M^k)\}$ is an additive subsemigroup of $\mathbb{N}_{\ge 1}$.
3. **Necessary Order Geometry & Top-Peeling Strict Covariance (`pa_unique_top_and_bottom`, `L452`; `pa_strictly_increasing_strict_cov`, `L571`) `[Lean-Verified]`**: Every finite poset admitting a full-support PA distribution necessarily has both a unique top element $\top$ and a unique bottom element $\bot$. Moreover, for any strictly increasing $v$ and any nonempty proper upset $U$, $\mathrm{Cov}_\pi(v, \mathbf{1}_U) > 0$ strictly, with an explicit uniform lower bound $\alpha \cdot \pi(\top) \cdot \pi_{\min} > 0$.
4. **Non-Trivial Numerical Semigroup Gap on $C_3$ (`c3_numerical_semigroup_2_5`, `L1269`) `[Lean-Verified]`**: Even on the 3-element chain $C_3 = \{0 < 1 < 2\}$ with uniform $\pi$, eventual monotonicity is strictly weaker than one-step monotonicity and can exhibit non-convex power gaps: the explicit strictly positive uniform-reversible chain $P_{C_3}$ has monotone-power set **exactly** $\langle 2, 5 \rangle = \{k \ge 1 : k = 2 \lor k \ge 4\}$, with Frobenius number $3$ (non-monotone at $k \in \{1, 3\}$, monotone at $k = 2$ and every $k \ge 4$).
5. **Lattice Obstructions on $M_3$ and $N_5$ (`m3_diamond_never_monotone`, `L1492`; `n5_pentagon_never_monotone`, `L1584`) `[Lean-Verified]`**: On both classical forbidden sublattices of Birkhoff's distributivity theorem—the 5-element diamond $M_3$ and pentagon $N_5$—the uniform distribution fails PA, and explicit strictly positive uniform-reversible rank-2 chains with strictly increasing subdominant eigenvectors fail stochastic monotonicity at **every** power $k \ge 1$.
6. **Boundary Examples (`m3_plus_top_restores_uniform_pa`, `L1692`; `b2_non_fkg_and_antichain_boundaries`, `L1884`) `[Lean-Verified]`**:
   - **Distributivity is NOT necessary for uniform PA or universal eventual monotonicity**: Adjoining a single top element above $M_3$ produces the 6-element non-distributive lattice $M_3 \oplus 1$, whose uniform distribution IS positively associated and therefore forces universal eventual stochastic monotonicity for every reversible chain with a strictly increasing subdominant mode.
   - **Distributivity is NOT sufficient without PA, and non-antichain is essential**: On the 4-element Boolean distributive lattice $B_2$, the non-FKG distribution $\pi_{B_2} = (1/10, 4/10, 4/10, 1/10)$ fails PA and admits a strictly positive reversible chain that is never monotone; conversely, on any $n$-element antichain ($n \ge 2$), every matrix is vacuously 1-step stochastically monotone while no full-support distribution is positively associated.

---

## 2. Self-Contained Primer for Set-Theory & Lean Beginners

To make every theorem self-contained for a reader familiar with basic set theory who is just beginning to read Lean 4 + Mathlib, each standard mathematical object is introduced below together with its explicit **textbook/paper reference** or **Mathlib entry point** on first use.

### 2.1 Order Theory & Poset Primitives

- **Finite Partial Order (`PartialOrder (Fin n)`)**: A binary relation $\le$ on a set $X$ that is reflexive ($x \le x$), transitive ($x \le y \land y \le z \implies x \le z$), and antisymmetric ($x \le y \land y \le x \implies x = y$).
  - *Entry points*: Stanley, *Enumerative Combinatorics*, Vol. 1, Ch. 3; Mathlib `Mathlib.Order.Defs.PartialOrder` (`PartialOrder`).
  - *Lean modeling note*: Rather than fixing only the canonical numerical order on `Fin n = {0, 1, ..., n-1}`, our module passes an explicit parameter `P : PartialOrder (Fin n)` to every definition and theorem (`L68`–`L161`), using `P.le x y` for $x \le_P y$. Concrete posets (`m3Poset`, `n5Poset`, `m3Plus1Poset`, `b2Poset`, `antichainPoset`) are constructed via `@[instance_reducible] def mkFinPoset` (`L85`).
- **Upper Set / Upset (`IsUpset P U`, `L68`)**: A subset $U \subseteq X$ (modeled in Lean as a predicate `U : Fin n → Prop`) is an *upset* (also called an *increasing event* or *order filter*) if $x \in U$ and $x \le_P y$ imply $y \in U$.
  - *Entry points*: Stanley, *Enumerative Combinatorics*, Vol. 1, §3.1; Esary–Proschan–Walkup (1967); Mathlib `IsUpperSet` (for implicit `LE` instances), mirrored explicitly for parameterized `P` by `IsUpset` (`L68`).
- **Non-Antichain Poset (`IsNonAntichain P`, `L72`)**: A poset having at least one strict comparability $x <_P y$ (i.e., `P.le x y ∧ x ≠ y`). An *antichain* (`antichainPoset n`, `L1875`) has no strict comparabilities ($x \le y \iff x = y$).
- **Monotone and Strictly Increasing Functions (`IsMonotone P f`, `L76`; `IsStrictlyInc P f`, `L80`)**: A function $f : X \to F$ into an ordered field $F$ is *monotone* if $x \le_P y \implies f(x) \le f(y)$, and *strictly increasing* if $x <_P y \implies f(x) < f(y)$.
- **Lattice Operations & Distributivity (`IsLub`, `L1676`; `IsGlb`, `L1680`)**: In a poset, the *join* $a \vee b$ is the least upper bound (`IsLub`) and the *meet* $a \wedge b$ is the greatest lower bound (`IsGlb`). A lattice is *distributive* if $a \wedge (b \vee c) = (a \wedge b) \vee (a \wedge c)$ for all $a, b, c$; by Birkhoff's characterization (Grätzer, *Lattice Theory: Foundation*, Ch. II), a lattice is non-distributive iff it contains $M_3$ (diamond) or $N_5$ (pentagon) as a sublattice.

### 2.2 Probability, Positive Association & Reversible Markov Chains

- **Archimedean Linearly Ordered Field (`[Field F] [LinearOrder F] [IsStrictOrderedRing F] [Archimedean F]`)**: A field $F$ equipped with a compatible total order in which every element is bounded above by some natural number (`exists_nat_gt`). Both $\mathbb{Q}$ and $\mathbb{R}$ are instances.
  - *Entry points*: Mathlib `Mathlib.Algebra.Order.Archimedean.Basic` (`Archimedean`, `exists_nat_gt`) and `Mathlib.Algebra.Order.Ring.Pow` (`one_add_mul_le_pow`, Bernoulli's inequality).
- **Full-Support Probability Distribution (`IsFullSupportProb pi`, `L119`)**: A weight function $\pi : \mathrm{Fin}\, n \to F$ with $\pi(x) > 0$ for all $x$ and $\sum_{x} \pi(x) = 1$ (using Mathlib's finite sum `Finset.sum` from `Mathlib.Algebra.BigOperators.Group.Finset.Basic`).
- **Expectation, Covariance, and $L^2(\pi)$ Norm (`expect`, `L123`; `cov`, `L127`; `l2NormSq`, `L131`)**:
  $$\mathbb{E}_\pi[f] = \sum_{x} \pi(x) f(x), \qquad \mathrm{Cov}_\pi(f, g) = \mathbb{E}_\pi[fg] - \mathbb{E}_\pi[f]\mathbb{E}_\pi[g], \qquad \|v\|_{L^2(\pi)}^2 = \mathbb{E}_\pi[v^2].$$
- **Positive Association (`IsPA P pi`, `L135`; `IsUpsetPA P pi`, `L139`)**: A distribution $\pi$ is *positively associated* (also called *associated* or satisfying the *FKG inequality*) on $(X, P)$ if $\mathrm{Cov}_\pi(f, g) \ge 0$ for all monotone $f, g : X \to F$. It is *upset-PA* if $\mathrm{Cov}_\pi(\mathbf{1}_U, \mathbf{1}_V) \ge 0$ for all upsets $U, V$, where $\mathbf{1}_U$ (`ind U`, `L97`) is the $0$–$1$ indicator function of $U$.
  - *Entry points*: Harris (1960); Esary–Proschan–Walkup (1967); Fortuin–Kasteleyn–Ginibre (1971); Kemperman (1977); Lindqvist (1988); note also Mathlib's `Mathlib.Combinatorics.SetFamily.FourFunctions.fkg` (and `holley`) for Boolean-lattice four-function inequalities, whereas our module works on arbitrary finite posets `P : PartialOrder (Fin n)` over ordered fields `F`.
- **Row-Stochastic Matrix & Reversible Markov Chain (`IsStochastic M`, `L143`; `IsStrictlyPos M`, `L147`; `IsReversible M pi`, `L151`)**: A matrix $M \in \mathrm{Mat}_n(F)$ (Mathlib `Matrix (Fin n) (Fin n) F` from `Mathlib.Data.Matrix.Mul`) is *row-stochastic* if $M_{ij} \ge 0$ and $\sum_j M_{ij} = 1$ for every row $i$. It is *$\pi$-reversible* (satisfies *detailed balance*) if $\pi(i) M_{ij} = \pi(j) M_{ji}$ for all $i, j$.
  - *Entry points*: Levin–Peres–Wilmer, *Markov Chains and Mixing Times*, Ch. 1 & Ch. 12; note also Mathlib's `Mathlib.LinearAlgebra.Matrix.Stochastic.rowStochastic` (we define an explicit predicate `IsStochastic M` over arbitrary `[Field F] [LinearOrder F] [IsStrictOrderedRing F]` so every theorem composes seamlessly with explicit `P`-parameterized poset operations).
- **Stochastic Monotonicity (`IsStochMonotone P M`, `L155`)**: A Markov transition matrix $M$ is *stochastically monotone* on $(X, P)$ if for every upset $U$, the transition probability $x \mapsto (M \mathbf{1}_U)(x) = \sum_{y \in U} M_{xy}$ is a monotone function of $x$ (`M.mulVec (ind U)` in Mathlib).
  - *Entry points*: Keilson–Kester (1977); Kamae–Krengel–O'Brien (1977); Lindqvist (1987); Fill–Machida (2001).
- **Numerical Semigroup & Frobenius Number**: An additive subsemigroup $S \subseteq \mathbb{N}$ (or $\mathbb{N}_{\ge 1}$) with finite complement in $\mathbb{N}$; its *Frobenius number* is the largest positive integer not in $S$. For $S = \langle 2, 5 \rangle = \{2, 4, 5, 6, \dots\}$, the Frobenius number is $3$.
  - *Entry points*: Rosales–García-Sánchez, *Numerical Semigroups*, Ch. 1.
- **Real Hermitian Spectral Theorem**: Every real symmetric (Hermitian) matrix $S \in \mathrm{Mat}_n(\mathbb{R})$ admits an orthonormal eigenbasis $u_1, \dots, u_n$ and real eigenvalues $\mu_1, \dots, \mu_n$ with $S = U \operatorname{diag}(\mu) U^\top$.
  - *Entry points*: Horn–Johnson, *Matrix Analysis*, §4.1; Mathlib `Mathlib.Analysis.Matrix.Spectrum` (`Matrix.IsHermitian.spectral_theorem`, `eigenvectorUnitary`, `eigenvectorBasis`, `eigenvalues`).
- **How to Read Lean Verification Receipts**: In Lean 4, `#print axioms <name>` reports every foundational axiom used anywhere in a theorem's proof tree. Standard classical mathematics in Lean/Mathlib uses at most `[propext, Classical.choice, Quot.sound]`; any `sorryAx` or custom axiom would immediately surface in `VerifyV4_60_1.lean`.

---

## 3. Complete 1-to-1 `M1`–`M8` Checklist Mapping Table

Every mandatory item `M1`–`M8` from the v4.0 release checklist is mapped 1-to-1 below to exact declarations, line numbers, verified axiom footprints, and report sections `[Lean-Verified]`.

| Checklist Item | Formal Lean Declaration(s) (`EventualStochMonotonePA.lean`) | Line(s) | Axioms (`VerifyV4_60_1.lean`) | Report Section |
| :--- | :--- | :--- | :--- | :--- |
| **M1** (Monotone cone & semigroup) | `monotone_upset_decomp_and_pa_iff_upset_pa` | `L257` | `[propext, Classical.choice, Quot.sound]` | §4.1 |
| **M1** (Monotone-power semigroup) | `monotone_powers_semigroup` (+ `isStochastic_mul`, `isStochastic_pow`) | `L425` (`L399`, `L413`) | `[propext, Classical.choice, Quot.sound]` | §4.1 |
| **M2** (Unique top & bottom) | `pa_unique_top_and_bottom` | `L452` | `[propext, Classical.choice, Quot.sound]` | §4.2 |
| **M2** (Top-peeling strict cov.) | `pa_strictly_increasing_strict_cov` | `L571` | `[propext, Classical.choice, Quot.sound]` | §4.2 |
| **M3** (Main exact biconditional) | `eventual_monotonicity_iff_pa` (+ `arch_geom_dominance`, `rank2Mat_properties`, `rank2_never_monotone`) | `L784` (`L653`, `L691`, `L753`) | `[propext, Classical.choice, Quot.sound]` | §4.3 |
| **M3 (Bonus)** (Real spectral bridge) | `reversible_real_spectral_hasSubdominantMode` (via `Matrix.IsHermitian.spectral_theorem`) | `L1037` | `[propext, Classical.choice, Quot.sound]` | §4.4 |
| **M4** ($C_3$ numerical semigroup $\langle 2,5\rangle$) | `c3_numerical_semigroup_2_5` (`P_C3`, `c3SpectralMat`, `c3Poset`) | `L1269` (`L1237`–`L1261`) | `[propext, Classical.choice, Quot.sound]` | §5.1 |
| **M5** ($M_3$ & $N_5$ obstructions) | `m3_diamond_never_monotone`, `n5_pentagon_never_monotone` | `L1492`, `L1584` | `[propext, Classical.choice, Quot.sound]` | §5.2 |
| **M6** ($M_3 \oplus 1$ uniform-PA recovery) | `m3_plus_top_restores_uniform_pa` (`m3Plus1Poset`, `IsLub`, `IsGlb`) | `L1692` (`L1651`–`L1684`) | `[propext, Classical.choice, Quot.sound]` | §5.3 |
| **M7** ($B_2$ non-FKG & antichain) | `b2_non_fkg_and_antichain_boundaries` (`b2Poset`, `piB2`, `P_B2`, `antichainPoset`) | `L1884` (`L1842`–`L1875`) | `[propext, Classical.choice, Quot.sound]` | §5.4 |
| **M8** (v4.0 integration & audit) | `MathlibEven.lean` import + `VerifyV4_60_1.lean` (31/31 audited) + this report | All (`L1`–`L1954`) | 31/31 strictly standard (`BAD = []`) | §6–§8 |

*Supporting helper lemmas also audited in `VerifyV4_60_1.lean` (all 20/20 strictly `[propext, Classical.choice, Quot.sound]`)*: `ind_pos` (`L102`), `ind_neg` (`L106`), `ind_monotone_of_upset` (`L109`), `expect_add` (`L172`), `expect_mul_left` (`L177`), `expect_const` (`L182`), `cov_comm` (`L187`), `cov_const_left` (`L193`), `cov_add_left` (`L198`), `cov_scale_left` (`L207`), `cov_shift_left` (`L215`), `cov_eq_expect_of_mean_zero` (`L220`), `cov_sum_left` (`L225`), `mulVec_const_of_stoch` (`L236`), `mulVec_sum` (`L242`), `isStochastic_mul` (`L399`), `isStochastic_pow` (`L413`), `arch_geom_dominance` (`L653`), `rank2Mat_properties` (`L691`), `rank2_never_monotone` (`L753`) `[Lean-Verified]`.

---

## 4. Core Theory & Concrete Proof Architecture (`M1`–`M3`)

### 4.1 Monotone Cone Geometry & the Monotone-Power Semigroup (`M1`)

**Theorem (`monotone_upset_decomp_and_pa_iff_upset_pa`, `L257`) `[Lean-Verified]`**: On any finite poset `(Fin n, P)` ($n \ge 1$) over any linearly ordered field $F$:
1. Every monotone function $f : \mathrm{Fin}\, n \to F$ decomposes as $f(x) = c + \sum_{r=1}^{m} w_r \mathbf{1}_{U_r}(x)$ with $w_r > 0$ and each $U_r$ an upset.
2. For any normalized weights $\sum_x \pi(x) = 1$, $\mathrm{IsPA}(P, \pi) \iff \mathrm{IsUpsetPA}(P, \pi)$.
3. For any row-stochastic matrix $M$, $\mathrm{IsStochMonotone}(P, M) \iff (\forall f,\; \mathrm{IsMonotone}(P, f) \implies \mathrm{IsMonotone}(P, Mf))$.

**Proof Insight (Bottom-Peeling Induction)**: Starting from the global minimum $c = \min_x f(x)$, let $S = \{x : c < f(x)\}$. We induct on $|S|$. If $S \neq \emptyset$, pick $x_0 \in S$ minimizing $f$ on $S$, set $M = f(x_0)$, $\alpha = M - c > 0$, and define the level upset $U_0 = \{x : M \le f(x)\}$. Subtracting $\alpha \mathbf{1}_{U_0}$ produces $f'(x) = f(x) - \alpha \mathbf{1}_{U_0}(x)$ which stays monotone, stays bounded below by $c$, and strictly decreases $|S|$ because $f'(x_0) = c$. Bilinearity and shift-invariance of `cov` then immediately give `IsPA ↔ IsUpsetPA`, and linearity of `M.mulVec` plus $M \mathbf{1} = \mathbf{1}$ gives equivalence with cone preservation `[Lean-Verified]`.

**Theorem (`monotone_powers_semigroup`, `L425`) `[Lean-Verified]`**: Stochastic monotonicity is closed under matrix multiplication of stochastic matrices, hence $\mathcal{M}(M) = \{k \ge 1 : \mathrm{IsStochMonotone}(P, M^k)\}$ is closed under addition ($a, b \in \mathcal{M}(M) \implies a + b \in \mathcal{M}(M)$). The proof uses `Matrix.mulVec_mulVec` together with Part 3 of `monotone_upset_decomp_and_pa_iff_upset_pa` and `isStochastic_pow` (`L413`) `[Lean-Verified]`.

### 4.2 Necessary Poset Geometry & Top-Peeling Strict Covariance (`M2`)

**Theorem (`pa_unique_top_and_bottom`, `L452`) `[Lean-Verified]`**: Every finite poset `(Fin n, P)` ($n \ge 1$) admitting a full-support PA distribution $\pi$ has both a unique top element $\top$ ($\forall x, x \le_P \top$) and a unique bottom element $\bot$ ($\forall x, \bot \le_P x$).

**Proof Insight (Downset-Cardinality Extremality + Disjoint-Upset Contradiction)**:
- To avoid any typeclass clash between `P` and `Fin`'s numerical order, existence of a maximal element above any $x$ is proved purely in terms of `P.le` by maximizing the downset cardinality $\deg(y) = |\{z : z \le_P y\}|$ over $\{y : x \le_P y\}$ (and dually minimizing $\deg(y)$ over $\{y : y \le_P x\}$ for minimal elements).
- If two distinct maximal elements $m \neq \top$ existed, their singletons $U_m = \{m\}$ and $U_\top = \{\top\}$ would be disjoint upsets, giving $\mathrm{Cov}_\pi(\mathbf{1}_{U_m}, \mathbf{1}_{U_\top}) = 0 - \pi(m)\pi(\top) < 0$, contradicting PA.
- Dually, if two distinct minimal elements $m \neq \bot$ existed, their complements $U_m = X \setminus \{m\}$ and $U_\bot = X \setminus \{\bot\}$ would be upsets with $\mathrm{Cov}_\pi(\mathbf{1}_{U_m}, \mathbf{1}_{U_\bot}) = (1 - \pi(m) - \pi(\bot)) - (1 - \pi(m))(1 - \pi(\bot)) = -\pi(m)\pi(\bot) < 0$, again contradicting PA `[Lean-Verified]`.

**Theorem (`pa_strictly_increasing_strict_cov`, `L571`) `[Lean-Verified]`**: Under full-support PA, for every strictly increasing $v : \mathrm{Fin}\, n \to F$ and every nonempty proper upset $U$, $\mathrm{Cov}_\pi(v, \mathbf{1}_U) > 0$.

**Proof Insight (Top-Peeling Decomposition)**: Since $\top$ exists and $U$ is a nonempty upset, $\top \in U$. Because $U$ is proper ($b \notin U$), the set $S = X \setminus \{\top\}$ is nonempty. Let $M = \max_{x \neq \top} v(x)$. Strict monotonicity of $v$ gives a strictly positive top margin $\alpha = v(\top) - M > 0$. Truncating $v$ at the top yields the monotone function $w(x) = M$ for $x = \top$ and $w(x) = v(x)$ for $x \neq \top$, satisfying
$$v = w + \alpha \mathbf{1}_{\{\top\}}.$$
By PA, $\mathrm{Cov}_\pi(w, \mathbf{1}_U) \ge 0$, whereas $\mathrm{Cov}_\pi(\mathbf{1}_{\{\top\}}, \mathbf{1}_U) = \pi(\top)(1 - \pi(U)) \ge \pi(\top)\pi(b) > 0$. Hence $\mathrm{Cov}_\pi(v, \mathbf{1}_U) \ge \alpha \cdot \pi(\top) \cdot \pi(b) > 0$ `[Lean-Verified]`.

### 4.3 Main Exact Biconditional (`M3a`: `eventual_monotonicity_iff_pa`, `L784`)

The predicate `HasSubdominantMode P M pi` (`L161`) captures the finite-field/ordered-field spectral expansion of a $\pi$-reversible chain with a simple, strictly increasing positive subdominant mode: there exist $0 < \lambda_2 < 1$, $0 \le \rho < \lambda_2$, $C \ge 0$, and a strictly increasing, $\pi$-mean-zero, nonzero-$L^2(\pi)$-norm vector $v_2$ such that for all $k \ge 1$ and all $i, j$:
$$\left|(M^k)_{ij} - \left(\pi(j) + \lambda_2^k \frac{v_2(i)\,\pi(j)\,v_2(j)}{\|v_2\|_{L^2(\pi)}^2}\right)\right| \le C \rho^k.$$

**Proof Insight — Forward Direction (`IsPA → Eventual Monotonicity`) `[Lean-Verified]`**:
1. Using the top-peeling argument uniformly across ALL nonempty proper upsets $U$ (bounding $\pi(b) \ge \pi_{\min} := \min_z \pi(z) > 0$) and defining the minimum strict eigenvector gap $d_{\min} := \min_{x <_P y} (v_2(y) - v_2(x)) > 0$ (nonempty because `IsNonAntichain P`), the leading $k$-step difference for any $x <_P y$ and any nonempty proper upset $U$ satisfies the **uniform positive lower bound**:
   $$\sum_{j \in U} \lambda_2^k \frac{(v_2(y) - v_2(x))\,\pi(j)\,v_2(j)}{\|v_2\|_{L^2(\pi)}^2} = \frac{(v_2(y) - v_2(x))\,\mathrm{Cov}_\pi(v_2, \mathbf{1}_U)}{\|v_2\|_{L^2(\pi)}^2}\,\lambda_2^k \ge B\,\lambda_2^k, \qquad B := \frac{d_{\min}\cdot \alpha \cdot \pi(\top) \cdot \pi_{\min}}{\|v_2\|_{L^2(\pi)}^2} > 0.$$
2. Meanwhile, the total residual across all $j \in U$ is bounded in magnitude by $A\,\rho^k$ with $A := 2 n C$.
3. By `arch_geom_dominance` (`L653`)—proved over any Archimedean ordered field using Mathlib's `exists_nat_gt` and Bernoulli's inequality `one_add_mul_le_pow`—there exists $k_0 \ge 1$ such that $A \rho^k \le B \lambda_2^k$ for all $k \ge k_0$. Together with the trivial full/empty upset cases, $M^k$ is stochastically monotone for all $k \ge k_0$ `[Lean-Verified]`.

**Proof Insight — Converse Direction (`Eventual Monotonicity → IsPA`) `[Lean-Verified]`**:
1. Suppose $\neg \mathrm{IsPA}(P, \pi)$. By `monotone_upset_decomp_and_pa_iff_upset_pa`, there exist upsets $U, V$ with $c_U := \mathrm{Cov}_\pi(\mathbf{1}_U, \mathbf{1}_V) < 0$.
2. Define the strictly increasing downset-cardinality function $h(x) = |\{z : z \le_P x\}|$. Choose $\varepsilon > 0$ small enough that $c_U + \varepsilon\,\mathrm{Cov}_\pi(h, \mathbf{1}_V) < 0$, and center $v_2(x) := (\mathbf{1}_U(x) + \varepsilon h(x)) - \mathbb{E}_\pi[\mathbf{1}_U + \varepsilon h]$. Then $v_2$ is strictly increasing, mean-zero, nonzero in $L^2(\pi)$ (since $P$ is non-antichain), and satisfies $\mathrm{Cov}_\pi(v_2, \mathbf{1}_V) < 0$.
3. Construct the explicit rank-2 reversible matrix `rank2Mat pi v2 lam2` (`L686`) with
   $$\lambda_2 := \frac{\|v_2\|_{L^2(\pi)}^2}{\|v_2\|_{L^2(\pi)}^2 + 2(\max_z v_2(z)^2 + 1)} \in (0, 1).$$
   By `rank2Mat_properties` (`L691`), $M = \mathrm{rank2Mat}(\pi, v_2, \lambda_2)$ is strictly positive, row-stochastic, $\pi$-reversible, satisfies $M^k = \mathrm{rank2Mat}(\pi, v_2, \lambda_2^k)$ for all $k \ge 1$, and obeys `HasSubdominantMode P M pi` with $\rho = C = 0$.
4. By `rank2_never_monotone` (`L753`), for the strict relation $x_0 <_P y_0$ and upset $V$:
   $$(M^k \mathbf{1}_V)(y_0) - (M^k \mathbf{1}_V)(x_0) = \lambda_2^k \frac{(v_2(y_0) - v_2(x_0))\,\mathrm{Cov}_\pi(v_2, \mathbf{1}_V)}{\|v_2\|_{L^2(\pi)}^2} < 0 \quad \forall k \ge 1,$$
   contradicting eventual monotonicity `[Lean-Verified]`.

### 4.4 Real Spectral-Theorem Bridge (`M3b`: `reversible_real_spectral_hasSubdominantMode`, `L1037`)

To demonstrate that `HasSubdominantMode` is not merely an abstract axiom but follows directly from standard real spectral theory in Mathlib, `reversible_real_spectral_hasSubdominantMode` (`L1037`) proves over $\mathbb{R}$ `[Lean-Verified]`:

- Given any full-support $\pi$-reversible matrix $M \in \mathrm{Mat}_n(\mathbb{R})$, define the symmetrized matrix $S_{ij} = \sqrt{\pi_i}\, M_{ij} / \sqrt{\pi_j}$ and diagonal similarity $D = \operatorname{diag}(\sqrt{\pi_i})$.
- Detailed balance $\pi_i M_{ij} = \pi_j M_{ji}$ implies `hS : S.IsHermitian` (`L1054`) and $M^k = D^{-1} S^k D$ (`L1080`).
- Applying Mathlib's `Matrix.IsHermitian.spectral_theorem` (`L1091`) gives $S^k = U \operatorname{diag}(\mu_r^k) U^\top$ with $U = \mathrm{hS.eigenvectorUnitary}$.
- Orthonormality `hS.eigenvectorBasis.orthonormal` translates directly into $\mathbb{E}_\pi[v_2] = 0$ and $\|v_2\|_{L^2(\pi)}^2 = 1$ for $v_2(i) = u_{r_1}(i)/\sqrt{\pi_i}$ (`L1114`–`L1137`).
- Peeling the stationary index $r_0$ and subdominant index $r_1$ out of the spectral sum yields an explicit uniform constant $C = \sum_{i,j,r} |(\sqrt{\pi_i})^{-1} u_r(i) u_r(j) \sqrt{\pi_j}|$ such that the tail is bounded by $C \rho^k$, establishing `HasSubdominantMode P M pi` `[Lean-Verified]`.

---

## 5. Concrete Witnesses, Obstructions & Boundary Examples (`M4`–`M7`)

### 5.1 Exact $C_3$ Numerical Semigroup $\langle 2, 5 \rangle$ with Frobenius Number $3$ (`M4`)

**Theorem (`c3_numerical_semigroup_2_5`, `L1269`) `[Lean-Verified]`**: On the 3-element chain $C_3 = \{0 < 1 < 2\}$ with uniform distribution $\pi = (1/3, 1/3, 1/3)$, define the strictly positive uniform-reversible chain
$$P_{C_3} := \frac{1}{3} J + \frac{1}{3}\,\frac{v_2 v_2^\top}{122} - \frac{1}{6}\,\frac{v_3 v_3^\top}{366}, \qquad v_2 = (-5, -4, 9)^\top,\quad v_3 = (13, -14, 1)^\top.$$
Then $P_{C_3}$ is strictly positive, row-stochastic, uniform-reversible, satisfies `HasSubdominantMode`, and for every $k \ge 1$:
$$\mathrm{IsStochMonotone}(C_3, P_{C_3}^k) \iff (k = 2 \lor 4 \le k).$$

**Proof Insight**: Because $\mathbf{1}, v_2, v_3$ are pairwise orthogonal with $\|v_2\|^2 = 122$ and $\|v_3\|^2 = 366$, matrix powers act diagonally on the spectral coefficients: $P_{C_3}^k = \mathrm{c3SpectralMat}((1/3)^k, (-1/6)^k)$. Factoring out the positive scale $(1/6)^k / 366$, the critical upset $U_{12} = \{1, 2\}$ across the transition $0 < 1$ reduces exactly to the integer inequality
$$15 \cdot 2^k + 351 \cdot (-1)^k \ge 0.$$
- At $k = 1$: $30 - 351 = -321 < 0$ (non-monotone).
- At $k = 2$: $60 + 351 = +411 > 0$ (monotone!).
- At $k = 3$: $120 - 351 = -231 < 0$ (non-monotone again!).
- At $k = 4$: $240 + 351 = +591 > 0$, and for all $k \ge 5$, $15 \cdot 2^k \ge 15 \cdot 32 = 480 > 351$ (monotone for every $k \ge 4$).

Thus $\mathcal{M}(P_{C_3}) = \langle 2, 5 \rangle = \{2, 4, 5, 6, \dots\}$ with Frobenius number $3$—proving that stochastic monotonicity can switch on at $k = 2$, turn off at $k = 3$, and stabilize permanently at $k \ge 4$ `[Lean-Verified]`.

### 5.2 Never-Monotone Reversible Chains on $M_3$ (Diamond) and $N_5$ (Pentagon) (`M5`)

**Theorems (`m3_diamond_never_monotone`, `L1492`; `n5_pentagon_never_monotone`, `L1584`) `[Lean-Verified]`**:
- **Diamond $M_3$** (`0 < 1, 2, 3 < 4`): With uniform $\pi = (1/5, \dots, 1/5)$, the upsets $U_1 = \{1, 2, 4\}$ and $U_2 = \{3, 4\}$ yield $\mathrm{Cov}_\pi(\mathbf{1}_{U_1}, \mathbf{1}_{U_2}) = -1/25 < 0$, so $\neg \mathrm{IsPA}(M_3, \pi)$. The explicit strictly positive uniform-reversible chain $P_{M_3} = \mathrm{rank2Mat}(\mathrm{unif}_5, (-5, -4, -4, 6, 7), 1/2)$ satisfies `HasSubdominantMode` yet fails stochastic monotonicity at **every** $k \ge 1$.
- **Pentagon $N_5$** (`0 < 1 < 2 < 4` and `0 < 3 < 4`): The same upsets $U_1 = \{1, 2, 4\}$ and $U_2 = \{3, 4\}$ again yield $\mathrm{Cov}_\pi(\mathbf{1}_{U_1}, \mathbf{1}_{U_2}) = -1/25 < 0$. The explicit strictly positive uniform-reversible chain $P_{N_5} = \mathrm{rank2Mat}(\mathrm{unif}_5, (-6, -5, -4, 7, 8), 1/2)$ satisfies `HasSubdominantMode` yet fails stochastic monotonicity at **every** $k \ge 1$.

### 5.3 Non-Distributive $M_3 \oplus 1$ Uniform-PA Recovery (`M6`)

**Theorem (`m3_plus_top_restores_uniform_pa`, `L1692`) `[Lean-Verified]`**: Adjoining a single new top element $5$ above the old top $4$ of $M_3$ produces the 6-element lattice $M_3 \oplus 1$ (`0 < 1, 2, 3 < 4 < 5`), which:
1. **Is non-distributive**: Explicitly witnessed by $2 \vee 3 = 4$, $1 \wedge 4 = 1$, $1 \wedge 2 = 0$, $1 \wedge 3 = 0$, $0 \vee 0 = 0$, and $1 \neq 0$, so $1 \wedge (2 \vee 3) \neq (1 \wedge 2) \vee (1 \wedge 3)$.
2. **Restores uniform Positive Association**: `IsPA m3Plus1Poset unif6` holds!
3. **Forces universal eventual monotonicity**: By direct invocation of `eventual_monotonicity_iff_pa`, every `unif6`-reversible stochastic chain on $M_3 \oplus 1$ with `HasSubdominantMode` is eventually stochastically monotone.

**Proof Insight (4-Branch Pigeonhole Reduction)**: For any two upsets $U, V$ on $M_3 \oplus 1$ with indicator bits $u_i, v_i \in \{0, 1\}$, we must prove $6 \sum_i u_i v_i - (\sum_i u_i)(\sum_i v_i) \ge 0$. All trivial cases where either upset is $\emptyset$, $\{5\}$, or all of $X$ simplify directly. In the single non-trivial regime ($u_0 = v_0 = 0$ and $u_4 = u_5 = v_4 = v_5 = 1$), let $a = u_1 + u_2 + u_3 \in \{0, 1, 2, 3\}$, $b = v_1 + v_2 + v_3 \in \{0, 1, 2, 3\}$, and $c = u_1 v_1 + u_2 v_2 + u_3 v_3$. By the elementary 3-element pigeonhole bound $c \ge \max(0, a + b - 3)$, the covariance numerator becomes
$$6(c + 2) - (a + 2)(b + 2),$$
which is non-negative across all four values $a \in \{0, 1, 2, 3\}$ (e.g., for $a = 2, b = 1$, $6(0+2) - 4 \cdot 3 = 0$—the extra top element $5$ shifts the tight inequality from $-1$ on $M_3$ up to $0$ on $M_3 \oplus 1$!) `[Lean-Verified]`.

### 5.4 Distributive Non-FKG $B_2$ & Antichain Boundaries (`M7`)

**Theorem (`b2_non_fkg_and_antichain_boundaries`, `L1884`) `[Lean-Verified]`**:
1. **Distributive lattice $B_2$ without PA**: On the 4-element Boolean lattice $B_2$ (`0 < 1, 2 < 3`), the full-support distribution $\pi_{B_2} = (1/10, 4/10, 4/10, 1/10)$ violates the FKG lattice condition ($1/10 \cdot 1/10 < 4/10 \cdot 4/10$) and fails PA on $U_1 = \{1, 3\}, U_2 = \{2, 3\}$ with $\mathrm{Cov}_{\pi_{B_2}}(\mathbf{1}_{U_1}, \mathbf{1}_{U_2}) = -3/20 < 0$. The strictly positive $\pi_{B_2}$-reversible chain $P_{B_2} = \mathrm{rank2Mat}(\pi_{B_2}, (-7, -1, 2, 3), 1/3)$ satisfies `HasSubdominantMode` yet fails stochastic monotonicity for **all** $k \ge 1$.
2. **Antichain boundary (`antichainPoset n`, $n \ge 2$)**: Every $n \times n$ matrix $M$ is vacuously 1-step stochastically monotone (`IsStochMonotone (antichainPoset n) M`), while NO full-support distribution $\pi$ is positively associated (by `pa_unique_top_and_bottom`, since an antichain of size $n \ge 2$ lacks a unique top element). This proves that the `IsNonAntichain P` hypothesis in `eventual_monotonicity_iff_pa` is mathematically indispensable `[Lean-Verified]`.

---

## 6. Verification & Hygiene Audit Summary (`M8`)

All verification gates were executed directly against the Lean 4 + Mathlib v4.37.0-rc1 kernel:

- **Full Library Build**: `lake build MathlibEven` — exit code `0`, **0 errors**, **0 warnings**.
- **Comprehensive Axiom Audit (`VerifyV4_60_1.lean`)**: `lake env lean VerifyV4_60_1.lean` — exit code `0`. All **31/31** theorem and lemma declarations (all 11 main theorems + all 20 supporting lemmas) report strictly `[propext, Classical.choice, Quot.sound]`, with **0** non-standard axioms (`BAD = []`).
- **Static Hygiene & Liveness Scan (`EventualStochMonotonePA.lean`, 1,954 lines)**:
  - `sorry`: `0`, `admit`: `0`, `native_decide`: `0`, custom `axiom`: `0`, `unsafe`: `0`.
  - Dead definitions / dead lemmas: `0` (all **71/71** declarations have `refs ≥ 2`).
  - Absolute local home-directory path leaks: `0`; CJK characters: `0`.

---

## 7. Explicit Prior-Art Cut & Literature Positioning

Relevant prior-art works are cited explicitly below:

1. **Positive Association & FKG Theory**:
   - T. E. Harris (1960), *"A lower bound for the critical probability in a certain percolation process"*, *Math. Proc. Cambridge Philos. Soc.* 56(1), 13–20.
   - J. D. Esary, F. Proschan, and D. W. Walkup (1967), *"Association of random variables, with applications"*, *Ann. Math. Statist.* 38(5), 1466–1474.
   - C. M. Fortuin, P. W. Kasteleyn, and J. Ginibre (1971), *"Correlation inequalities on some partially ordered sets"*, *Comm. Math. Phys.* 22, 89–103.
   - J. H. B. Kemperman (1977), *"On the FKG-inequality for measures on a partially ordered space"*, *Indag. Math.* 80(4), 313–331.
   - B. H. Lindqvist (1988), *"Association of probability measures on partially ordered spaces"*, *J. Multivariate Analysis* 26(2), 111–132.
2. **Stochastic Monotonicity & Eventual / $k$-Step Monotonicity of Markov Chains**:
   - J. Keilson and A. Kester (1977), *"Monotone matrices and monotone Markov processes"*, *Stochastic Processes and their Applications* 5(3), 231–241.
   - T. Kamae, U. Krengel, and G. L. O'Brien (1977), *"Stochastic Inequalities on Partially Ordered Spaces"*, *Ann. Probab.* 5(6), 899–912.
   - B. H. Lindqvist (1987), *"Monotone and associated Markov chains, with applications to reliability theory"*, *J. Appl. Probab.* 24(3), 679–695.
   - J. A. Fill and M. Machida (2001), *"Stochastic Monotonicity and Realizable Monotonicity"*, *Ann. Probab.* 29(2), 938–978.
   - M.-A. Guerry (2022), *"On monotone Markov chains and properties of monotone matrix roots"*, *Special Matrices* **11**(1), `20220172` (DOI `10.1515/spma-2022-0172`); B. Vagenende, B. F. Verbeken, and M.-A. Guerry (2026), *"Eigenvalue regions and realising monotone stochastic matrices"*, *Electron. J. Linear Algebra* **42**, 387–398 (`arXiv:2502.01314`) *(note: both study one-step monotone matrices / monotone roots, not eventual monotonicity)*.
3. **Cone-Preserving & Eventually Cone-Invariant Matrix Theory**:
   - J. S. Vandergraft (1968), *"Spectral properties of matrices which have invariant cones"*, *SIAM J. Appl. Math.* 16, 1208–1222.
   - D. Noutsos and M. J. Tsatsomeros (2008), *"Reachability and holdability of nonnegative states"*, *SIAM J. Matrix Anal. Appl.* 30(2), 700–712.
   - M. Kasigwa and M. J. Tsatsomeros (2017), *"Eventual Cone Invariance"*, *Electron. J. Linear Algebra* **32**, 204–216 (DOI `10.13001/1081-3810.3484`).
   - J. Glück and J. Hölz (2023), *"Eventual cone invariance revisited"*, *Linear Algebra Appl.* **675**, 274–293 (`arXiv:2303.07809v2`; note Theorem 5.1 addresses continuous-time matrix exponentials, not discrete-time powers).

### Exact Boundary Between Prior Art and Our Formalized Module

- **What Prior Art Covers**:
  - One-step stochastic monotonicity and its relation to coupling / realizable monotonicity (Keilson–Kester 1977; Kamae–Krengel–O'Brien 1977; Fill–Machida 2001), as well as monotone matrix roots and eigenvalue regions of one-step monotone stochastic matrices (Guerry 2022; Vagenende–Verbeken–Guerry 2026, `arXiv:2502.01314`).
  - Propagation of positive association along one-step monotone Markov chains (Lindqvist 1987, 1988; Esary–Proschan–Walkup 1967) and the FKG sufficient condition on distributive lattices and partially ordered spaces (Fortuin–Kasteleyn–Ginibre 1971; Kemperman 1977).
  - Spectral conditions for a matrix to be *eventually cone-preserving* for a general proper cone $K$ in discrete time (Vandergraft 1968; Noutsos–Tsatsomeros 2008; **Kasigwa–Tsatsomeros 2017**; **Glück–Hölz 2023**, `arXiv:2303.07809v2` (continuous-time)), where positive association of $\pi$ corresponds geometrically to the acute-cone inclusion $K_0 \subseteq K_0^*$ for the centered monotone cone in $L^2(\pi)$ (linking directly to `M2b` / `pa_strictly_increasing_strict_cov`).
- **What Our Formalized Module Establishes (`EventualStochMonotonePA.lean`) `[Lean-Verified]`**:
  - **Exact stationary-measure biconditional over ordered fields**: For reversible Markov chains on any finite non-antichain poset $(X, P)$ over an Archimedean ordered field $F$, `eventual_monotonicity_iff_pa` proves the exact equivalence between positive association of $\pi$ (`IsPA P pi`) and universal eventual stochastic monotonicity for all $\pi$-reversible chains satisfying `HasSubdominantMode P M pi`, via `pa_strictly_increasing_strict_cov` (reflecting the acute-cone interiority property $K_0 \subseteq K_0^*$) and the rank-2 converse `rank2Mat_properties` / `rank2_never_monotone`.
  - **Direct real spectral-theorem bridge in Mathlib**: `reversible_real_spectral_hasSubdominantMode` connects Mathlib's `Matrix.IsHermitian.spectral_theorem` directly to `HasSubdominantMode` via $S = D^{1/2} M D^{-1/2}$.
  - **Exact numerical-semigroup and lattice-obstruction boundary examples**: The explicit $C_3$ chain with monotone-power semigroup $\langle 2, 5 \rangle$ (Frobenius number $3$), the explicit never-monotone reversible chains on $M_3$ and $N_5$, non-distributive uniform-PA recovery on $M_3 \oplus 1$, and the distributive non-FKG $B_2$ and antichain boundary examples.

---

## 8. Originality Input Packet & Mathlib Overlap Note

- **Case ID / Track**: `60-1` (`R06`, Even Track)
- **Tier**: Provisional Tier 2 (Remediation Pending) (originality assessed independently; see v5.1 Audit Notice above).
- **Mathlib4 Overlap Note**: Mathlib4 (`v4.37.0-rc1`) provides `Mathlib.Combinatorics.SetFamily.FourFunctions.fkg` (and `holley`) on Boolean lattices, `Mathlib.LinearAlgebra.Matrix.Stochastic.rowStochastic` for row-stochastic matrices, and `Mathlib.Analysis.Matrix.Spectrum` (`Matrix.IsHermitian.spectral_theorem`). Here we keep explicit `P`-parameterized predicates (`IsUpset`, `IsMonotone`, `IsPA`, `IsStochastic`, `IsStochMonotone`) over arbitrary finite posets `P : PartialOrder (Fin n)` and Archimedean ordered fields `F`, while bridging directly to `Matrix.IsHermitian.spectral_theorem` over $\mathbb{R}$.
- **Closest Prior Art Identified**:
  - Lindqvist (1987, 1988), Kemperman (1977), and Fill–Machida (2001) on PA and one-step stochastic monotonicity; Guerry (2022) and Vagenende–Verbeken–Guerry (2026, `arXiv:2502.01314`) on monotone stochastic matrices and monotone matrix roots.
  - Vandergraft (1968), Noutsos–Tsatsomeros (2008), **Kasigwa–Tsatsomeros (2017)** on discrete-time eventual cone invariance and **Glück–Hölz (2023)** (`arXiv:2303.07809v2`) on continuous-time eventual cone invariance.
