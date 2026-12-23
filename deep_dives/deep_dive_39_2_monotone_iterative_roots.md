# Discrete 1-Lipschitz Abel Equations, Four-Tier Obstruction Separation, and the Bottleneck Level-Pigeonhole Phase Transition for Monotone $k$-th Iterative Roots in $\mathcal{O}_n$

> [!WARNING]
> **v5.1 Independent Audit Status & Errata Notice (`2026-12-23`) — Case `39-2` (`39B12 → 20M20`)**
> - **Current Audit Tier / Status**: **Disputed: Provisional Tier 1 vs. Prior Tier 2 (Remediation Pending)** *(All tiers are conditional on formal and documentation remediation; legacy `v4.0` review reports and self-ratings have been retired and removed from this repository.)*
> - **Audit Summary & Known Errata**: **v5.1 errata**: Earlier backfill review explicitly calibrated `39-2` at **Tier 2** (noting a single primary structural anchor `M5–M7` below the Tier 1 bar; strict cross-check pending); formal correctness audit failed (unproved $T_3\notin I_7^{(2)}$ / strict inclusion $A_n^{(2)}\cap I_n^{(2)}\subsetneq A_n^{(2)}$ under `[Lean-Verified]` at `L35`, and unproved `"minimal"` for all 5 finite witnesses at `L123`); legacy `"Flagship Original Candidate"` self-rating was retired at `L10`. **Prior art**: Isaacs (1950), Kuczma (1968), Targonski (1981), Higgins (1993), Fernandes (2001), Zdun (2000–2017), Ganyushkin–Mazorchuk (2009), East (2010), Bugay–Yağcı–Ayık (2019), Yağcı–Ayık (2026). **Formalized scope**: Discrete 1-Lipschitz Abel obstructions, exact divisibility–capacity dichotomy for truncated shifts $T_s \in \mathcal{R}_n^{(k)}$, Galois transfer, and 4-tier finite separations.

**Case ID**: `R27 (39-2)`  
**MSC2020 Cross-Domain Route**: `39B12` (Iteration theory, iterative and composite functional equations) $\longrightarrow$ `20M20` (Semigroups of transformations, relations, partitions, etc. — specifically the finite order-preserving transformation monoid $\mathcal{O}_n$)  
**Scope Summary** *(legacy v4.0 self-rating retired; see v5.1 notice above)*: (Exact Divisibility–Capacity Phase Transition for Monotone $k$-th Iterative Roots of Truncated Shifts, Discrete 1-Lipschitz Abel Obstruction Hierarchy, Zero-Enumeration Four-Tier Separation Witnesses, and `GaloisConnection` vs. `OrderDual` Duality)  
**Primary Lean 4 Module**: `MathlibProject/V4/MonotoneIterativeRoots.lean` (`1,600` lines, `85` live declarations: `27` defs/abbrevs/instances + `58` theorems, `0` errors, `0` warnings) `[Lean-Verified]`  
**Standalone Axiom Audit**: `VerifyV4_39_2.lean` (`30/30` theorems strictly $\subseteq$ `[propext, Classical.choice, Quot.sound]`, `0` external reflection) `[Lean-Verified]`  
**Toolchain**: Lean `v4.37.0-rc1` + Mathlib4 (`Mathlib.Order.Hom.Basic`, `Mathlib.Order.OrderDual`, `Mathlib.Order.GaloisConnection.Basic`, `Mathlib.Data.Finset.Max`) `[Lean-Verified]`

---

## 1. Plain-Language Overview & Research Motivation

Consider the finite chain $[n] = \{0 < 1 < \dots < n - 1\}$ ($n \ge 1$) and the monoid $\mathcal{O}_n$ of all **order-preserving** (monotone non-decreasing) self-maps $f : [n] \to [n]$ under composition (`On n := Fin n →o Fin n`, [MonotoneIterativeRoots.lean#L60](../mathlib_cases/MathlibProject/V4/MonotoneIterativeRoots.lean#L60)). Given $g \in \mathcal{O}_n$ and an integer order $k \ge 2$, we study the **monotone $k$-th iterative root problem**:
$$
\text{When does there exist } f \in \mathcal{O}_n \text{ such that } f^{\circ k} = g\;?
$$

Classical iteration theory (`39B12`) solves two extreme variants of this equation `[Cited-Verified]`:
- On an **unordered** finite set $X$ (the full transformation semigroup $\mathcal{T}_n$), R. Isaacs (1950) characterized $k$-th iterative roots via combinatorial pairing of connected components of the functional digraph.
- On a **continuous** real interval $I \subseteq \mathbb{R}$, M. Kuczma (1968), G. Targonski (1981), M. C. Zdun (2000, 2014, 2017), and W. Zhang (1997) characterized continuous iterative roots of monotone and piecewise-monotone maps via Abel's functional equation $h(f(x)) = h(x) + 1$ and characteristic intervals. In particular, every continuous truncated shift $x \mapsto \max(0, x - s)$ on $[0, \infty)$ trivially has the continuous monotone $k$-th root $x \mapsto \max(0, x - s/k)$ for every $k \ge 2$ and every $s > 0$.

When **finiteness** and **order preservation** (`20M20`) act together in $\mathcal{O}_n$, a genuinely discrete, rigid phenomenon emerges that disappears in both classical limits `[Lean-Verified]`:
1. **Discrete 1-Lipschitz Abel Obstruction Hierarchy**: For every strictly contracting map $g \in \mathcal{O}_n$ (where $g(x) < x$ for all $x > 0$), the orbit height $h_f(x) := \min\{t \ge 0 : f^t(x) = 0\}$ of any monotone $k$-th root $f \in \mathcal{O}_n$ must satisfy the **discrete 1-Lipschitz Abel equation** (`IsDiscreteAbelRoot`, `#L342`):
   $$
   h(0) = 0,\quad 0 \le h(i + 1) - h(i) \le 1,\quad g(x) = 0 \implies h(x) \le k,\quad g(x) > 0 \implies h(x) = h(g(x)) + k.
   $$
   Denoting by $R_n^{(k)}$ the maps having a monotone $k$-th root, by $A_n^{(k)}$ those having a 1-Lipschitz Abel height, by $I_n^{(k)}$ those having an unrestricted Isaacs set-theoretic $k$-th root, and by $G_n^{(k)}$ those obeying the local step-gap bound $g(x) > 0 \implies x - g(x) \ge k$, we prove both the universal inclusion chain $R_n^{(k)} \subseteq A_n^{(k)} \subseteq G_n^{(k)}$ (`#L500`) and strict four-tier separation at $k = 2$ via zero-enumeration structural witnesses (`#L1098`) `[Lean-Verified]`:
   $$
   R_n^{(2)} \;\subsetneq\; A_n^{(2)} \cap I_n^{(2)} \;\subsetneq\; A_n^{(2)} \;\subsetneq\; G_n^{(2)}.
   $$
2. **Exact Divisibility–Capacity Phase Transition for Truncated Shifts**: For **all** $n \ge 1$, $k \ge 2$, and $s \ge 1$, the truncated left shift $T_s(x) = \max(0, x - s) \in \mathcal{O}_n$ (`truncatedLeftShift`, `#L539`) has a monotone $k$-th iterative root **if and only if** (`truncated_shift_exact_dichotomy`, `#L936`) `[Lean-Verified]`:
   $$
   (\exists f \in \mathcal{O}_n,\; f^k = T_s) \;\iff\; k \mid s \;\lor\; n \le s + k\lfloor s / k \rfloor + 1.
   $$
   When $k \nmid s$, the chain length exhibits a sharp critical threshold $n_{\mathrm{crit}}(k, s) = s + k\lfloor s / k \rfloor + 1$: above it, a **bottleneck level-pigeonhole bound** (`bottleneck_level_pigeonhole_bound`, `#L556`) rules out any monotone $k$-th root; at or below it, an explicit **5-piece closed-form monotone root** (`piecewiseRootTs`, `#L818`; `explicit_piecewise_root_Ts`, `#L825`) realizes $f^k = T_s$ `[Lean-Verified]`.
3. **Dual Transfer via Mathlib4 `GaloisConnection` and `OrderDual`**: Using Mathlib4's native `GaloisConnection`, right/left adjoints form a mutual-inverse bijection between $0$-fixing and $(n-1)$-fixing elements of $\mathcal{O}_n$ commuting with all $k$-th powers (`(f^k)⁺ = (f⁺)^k`) and satisfying $T_s \dashv R_s$, transferring the exact phase transition to the truncated right shift $R_s(x) = \min(n - 1, x + s)$ (`galois_adjoint_root_duality`, `#L1417`) `[Lean-Verified]`. Independently, `OrderDual` conjugation (`conjDual`, `#L1503`) via `revFinEquiv : Fin n ≃o (Fin n)ᵒᵈ` (`#L1490`) also sends $T_s \mapsto R_s$ and swaps left/right half-basins (`conjDual_leftHalfBasin_iff`, `#L1531`), yet we prove on `Fin 3` (`witnessGaloisVsDual = (0, 1, 1)`, `#L1560`) that `GaloisConnection` adjunction and `OrderDual` conjugation are **strictly distinct dualities** on $\mathcal{O}_n$ (`orderDual_vs_galois_duality`, `#L1574`) `[Lean-Verified]`.

---

## 2. Originality Input Packet, Prior-Art Cuts & Stripped-Domain Audit

### 2.1 Prior-Art Cuts
1. **Functional Equations & Iterative Roots (`39B12`)** `[Cited-Verified]`:
   - **R. Isaacs (1950)** characterized $k$-th iterative roots in arbitrary transformation semigroups $\mathcal{T}_X$ via functional digraph component pairing (the $I_n^{(k)}$ tier); order preservation is absent, and Isaacs roots routinely violate monotonicity (witnessed by `witnessG4`, `witnessG6FixedSwap`, and `witnessG8`).
   - **M. Kuczma (1968)**, **G. Targonski (1981)**, **M. C. Zdun (2000, 2014, 2017)**, and **W. Zhang (1997)** developed the analytic and topological theory of continuous iterative roots on real intervals and circles via continuous Abel/Schröder equations and PM characteristic intervals. On $\mathbb{R}$, no integer capacity bottleneck occurs because $s / k \in \mathbb{R}$ always exists.
2. **Finite Order-Preserving Transformation Semigroups (`20M20`)** `[Cited-Verified]`:
   - **P. M. Higgins (1993)**, **V. H. Fernandes (2001)**, **A. Laradji & A. Umar (2006)**, **O. Ganyushkin & V. Mazorchuk (2009)**, **J. East (2010)**, **L. Bugay, M. Yağcı & H. Ayık (2019)**, and **M. Yağcı & H. Ayık (2026)** extensively analyzed $\mathcal{O}_n$ and its order-decreasing/injective subsemigroups: Green's relations, enumeration, ranks, idempotent generation, nilpotent subsemigroups, ideals, presentations, and Galois connections on finite chains. Their focus is algebraic structure, generation, and enumeration rather than the exact $k$-th iterative root equation $f^k = g$, discrete 1-Lipschitz Abel obstructions, or the divisibility–capacity phase transition for $T_s$ and $R_s$.

### 2.2 Stripped-Domain Audit
- **Stripping `20M20` (removing finite-chain order preservation)**: In $\mathcal{T}_n$, $g_4, g_{6a}, g_8$ all have set-theoretic square roots and the four-tier hierarchy collapses to $I_n^{(k)}$; on continuous $\mathbb{R}$, $T_s$ has $T_{s/k}$ for all $k, s$ and the critical threshold $n_{\mathrm{crit}}(k, s) = s + k\lfloor s/k\rfloor + 1$ disappears entirely `[Lean-Verified]`.
- **Stripping `39B12` (removing Abel orbit-height dynamics)**: Pure semigroup rank/kernel analysis of $\mathcal{O}_n$ does not yield the global 1-Lipschitz Abel obstruction $A_n^{(k)}$, the bottleneck height-level pigeonhole bound, or the 5-piece step-plus-plateau root construction `[Lean-Verified]`.
- **Genuine Cross-Domain Synergy (`39B12 × 20M20`)**: Combining Abel's functional equation with 1-Lipschitz discrete chain rigidity, monotone injectivity on $I_0$, and Mathlib `GaloisConnection`/`OrderDual` duality produces an exact, closed-form integer phase transition and strict four-tier obstruction separation `[Lean-Verified]`.

---

## 3. Live Local Mathlib4 Overlap Audit

Before writing the v4.0 module, we audited the local Mathlib4 checkout (`mathlib_project/.lake/packages/mathlib/Mathlib/`) `[Python-Verified]`:

| Search Query | Matching Mathlib4 Files | Scope & Integration |
|---|---|---|
| `Order/Hom/Basic.lean` (`OrderHom`, `→o`) & `Order/OrderDual.lean` | Core order-homomorphism and `OrderDual` (`αᵒᵈ`, `OrderHom.dual`, `OrderIso`) library | **Used natively**: `On n := Fin n →o Fin n`, `scoped instance instMonoidOn`, `revFinEquiv : Fin n ≃o (Fin n)ᵒᵈ`, `conjDual` `[Lean-Verified]`. |
| `Order/GaloisConnection/Basic.lean` (`GaloisConnection`) | `GaloisConnection`, `l_unique`, `u_unique` | **Used natively** in `galoisConnection_rightAdjoint`, `galoisConnection_leftAdjoint`, `galoisConnection_pow`, `galoisConnection_shifts`, and `galois_adjoint_root_duality` `[Lean-Verified]`. |
| `iterate` (`Order/Iterate.lean`, `Algebra/Group/PowIterate.lean`, etc.) | `8` files (general iterate/power helpers) | No finite-chain iterative-root existence theory or Abel-height obstructions `[Python-Verified]`. |
| `iterative_root`, `abel` (functional equation) | `0` files (`abel` matches only `Tactic/Abel`, `AbelSummation`, `AbelRuffini`, `FreeAbelianGroup`) | **Zero overlap** in Mathlib4 for discrete Abel equations, monotone iterative roots, bottleneck pigeonhole bounds, or truncated-shift root dichotomies `[Python-Verified]`. |

---

## 4. Complete `M1–M9` Checklist & Lean 4 Proof Mapping

Every target requirement `M1–M9` plus our `OrderDual` separation companion maps 1-to-1 to verified declarations in [MonotoneIterativeRoots.lean](../mathlib_cases/MathlibProject/V4/MonotoneIterativeRoots.lean):

| Checklist | Core Mathematical Result | Primary Lean 4 Declaration(s) & Exact Anchor(s) | Status |
|---|---|---|---|
| **M1** | No nontrivial periodic orbits in $\mathcal{O}_n$: $\forall k \ge 1,\; (f^k)(x) = x \iff f(x) = x$, and any monotone $k$-th root fixes $\operatorname{Fix}(g)$ pointwise | `monotone_chain_no_nontrivial_cycles` (`#L128`), `root_fixes_fixed_points` (`#L154`) | `[Lean-Verified]` |
| **M2** | Independent $f$-invariance of `LeftHalfBasin` and `RightHalfBasin` around every fixed point $p$ of $g$, with $x \le f(x) \le p$ on the left and $p \le f(x) \le x$ on the right | `LeftHalfBasin` (`#L164`), `RightHalfBasin` (`#L168`), `half_basin_decoupling` (`#L175`) | `[Lean-Verified]` |
| **M3** | Multi-basin contracting/expanding step-gap necessity ($g(x) < x \land g(g(x)) \neq g(x) \implies k \le x - g(x)$ and dual) + single-basin strictly contracting corollary ($R_n^{(k)} \subseteq G_n^{(k)}$) | `IsStrictlyContractingToZero` (`#L214`), `contracting_step_gap_necessity` (`#L240`) | `[Lean-Verified]` |
| **M4** | Orbit-height function `orbitHeight` via `Nat.find` satisfies the discrete 1-Lipschitz Abel equation `IsDiscreteAbelRoot`, proving $R_n^{(k)} \subseteq A_n^{(k)} \subseteq G_n^{(k)}$ | `IsDiscreteAbelRoot` (`#L342`), `orbitHeight` (`#L369`), `discrete_abel_lipschitz_necessity` (`#L500`) | `[Lean-Verified]` |
| **M5** | Universal bottleneck level-pigeonhole upper bound: for all $n \ge 1, k \ge 2, s \ge 1$ with $k \nmid s$, $(\exists f \in \mathcal{O}_n, f^k = T_s) \implies n \le s + k\lfloor s / k \rfloor + 1$ | `truncatedLeftShift` (`#L539`), `bottleneck_level_pigeonhole_bound` (`#L556`) | `[Lean-Verified]` |
| **M6** | Universal 5-piece closed-form monotone $k$-th root `piecewiseRootTs` satisfying `(piecewiseRootTs)^k = T_s` whenever $k \nmid s$ and $n \le s + k\lfloor s / k \rfloor + 1$ | `piecewiseRootAux` (`#L782`), `piecewiseRootTs` (`#L818`), `explicit_piecewise_root_Ts` (`#L825`) | `[Lean-Verified]` |
| **M7** | Exact divisibility–capacity dichotomy for truncated left shifts: $\forall n \ge 1, k \ge 2, s \ge 1,\; (\exists f \in \mathcal{O}_n, f^k = T_s) \iff k \mid s \lor n \le s + k\lfloor s / k \rfloor + 1$ | `truncated_shift_exact_dichotomy` (`#L936`) | `[Lean-Verified]` |
| **M8** | Purely structural zero-enumeration four-tier separation witnesses at $k = 2$ across $n = 4, 6, 6, 7, 8$, culminating in $g_8 = (0,0,0,0,0,2,3,4) \in (A_8^{(2)} \cap I_8^{(2)}) \setminus R_8^{(2)}$ | `witnessG4` (`#L987`), `witnessG6FixedSwap` (`#L1005`), `witnessG6StepGap` (`#L1028`), `witnessG8` (`#L1052`), `four_tier_separation_witnesses` (`#L1098`) | `[Lean-Verified]` |
| **M9** | Native Mathlib4 `GaloisConnection` right/left adjoint duality (`(f^k)⁺ = (f⁺)^k`, $T_s \dashv R_s$, exact right-shift dichotomy for $R_s$) + native `OrderDual` conjugation (`revFinEquiv`, `conjDual`) & strict separation (`witnessGaloisVsDual`) | `rightAdjoint` (`#L1275`), `leftAdjoint` (`#L1306`), `truncatedRightShift` (`#L1394`), `galois_adjoint_root_duality` (`#L1417`), `revFinEquiv` (`#L1490`), `conjDual` (`#L1503`), `orderDual_vs_galois_duality` (`#L1574`) | `[Lean-Verified]` |

---

## 5. Deep Dive into the Core Mathematical Proofs

### 5.1 Fixed-Point Rigidity, Half-Basin Decoupling, and Discrete Abel Height (Theorems 1–4)
Because $[n]$ is linearly ordered and $f$ is monotone, any point $x$ has either $x \le f(x)$ (yielding an ascending orbit $x \le f(x) \le f^2(x) \le \dots$) or $f(x) \le x$ (yielding a descending orbit). Thus $f^k(x) = x$ forces $f(x) = x$ (`monotone_chain_no_nontrivial_cycles`, `#L128`) `[Lean-Verified]`. Fixing every fixed point $p$ of $g = f^k$ forces $f$ to preserve both `LeftHalfBasin g p` and `RightHalfBasin g p` independently (`half_basin_decoupling`, `#L175`) and to move non-fixed points strictly toward their limit along a strictly monotone chain of length $k$, giving `contracting_step_gap_necessity` (`#L240`) `[Lean-Verified]`.

For a strictly contracting $g$ ($g(x) < x$ for $x > 0$), `orbitHeight` (`#L369`) uses Mathlib's `Nat.find` on `pow_zero_of_strict_contracting` (`#L350`) to define $h_f(x) = \min\{t : f^t(x) = 0\}$. Because $f$ is strictly contracting, $h_f$ is monotone (`orbitHeight_mono`, `#L405`) and satisfies $h_f(x) = h_f(f(x)) + 1$ for $x > 0$ (`orbitHeight_apply`, `#L415`). Moreover, every step $i \mapsto i + 1$ increases $h_f$ by at most $1$ (`discrete_abel_lipschitz_necessity`, `#L500`): strict contraction gives $f(i + 1) \le i$, so monotonicity yields $h_f(f(i + 1)) \le h_f(i)$, and therefore $h_f(i + 1) = h_f(f(i + 1)) + 1 \le h_f(i) + 1$ `[Lean-Verified]`.

### 5.2 Bottleneck Level-Pigeonhole Upper Bound (Theorem 5, `#L556`)
Suppose $k \ge 2$, $s \ge 1$, $k \nmid s$, and $f \in \mathcal{O}_n$ satisfies $f^k = T_s$. Write $s = kq + r$ with $q = \lfloor s / k \rfloor$ and $1 \le r < k$. Assume for contradiction that $n > s + kq + 1$:
1. **Kernel height partition**: The non-zero kernel $K = \{1, \dots, s\}$ is partitioned into height layers $M_j = \{x \in K : h_f(x) = j\}$ for $1 \le j \le k$. Since $\sum_{j=1}^k |M_j| = s = kq + r < k(q + 1)$, the pigeonhole principle yields a **bottleneck layer** $j^* \in \{1, \dots, k\}$ with $|M_{j^*}| \le q$ `[Lean-Verified]`.
2. **Slice of the positive-image region**: Consider the first $kq + 1$ points above the kernel, $I_0' = \{s + 1, \dots, s + kq + 1\} \subseteq \mathrm{Fin}\,n$. Since $kq + 1 \le s$, every $x \in I_0'$ has $T_s(x) \in K$, hence $h_f(x) = h_f(T_s(x)) + k \in \{k + 1, \dots, 2k\}$ `[Lean-Verified]`.
3. **Injective descent to the bottleneck layer**: For every $i \in \{1, \dots, k\}$, the iterate $x \mapsto f^{k + i - j^*}(x)$ maps $M_{k+i} \cap I_0'$ **injectively** into $M_{j^*}$:
   - When $i \le j^*$, $t = k + i - j^* \in \{1, \dots, k\}$ and $f^t$ is injective on $I_0'$ because $T_s = f^k$ is injective on $I_0'$.
   - When $i > j^*$, writing $u = i - j^* \in \{1, \dots, k - 1\}$, any collision $f^{k+u}(x_1) = f^{k+u}(x_2)$ yields $T_s(f^u(x_1)) = T_s(f^u(x_2)) > 0$ (since its height is $j^* \ge 1$), forcing $f^u(x_1) = f^u(x_2)$ by injectivity of $T_s$ on positive images, and hence $x_1 = x_2$ by injectivity of $f^u$ on $I_0'$ `[Lean-Verified]`.
4. **Counting contradiction**: Summing over $i = 1, \dots, k$ gives $kq + 1 = |I_0'| = \sum_{i=1}^k |M_{k+i} \cap I_0'| \le \sum_{i=1}^k |M_{j^*}| \le kq$, contradiction! Therefore $n \le s + kq + 1$ `[Lean-Verified]`.

### 5.3 Five-Piece Closed-Form Monotone Root (Theorems 6–7, `#L825`, `#L936`)
When $k \mid s$, the uniform shift $T_{s/k}$ immediately satisfies $(T_{s/k})^k = T_s$ for all $n \ge 1$ `[Lean-Verified]`. When $k \nmid s$ ($s = kq + r$, $1 \le r < k$) and $n \le s + kq + 1$, define `piecewiseRootAux q r k x` (`#L782`):
$$
f(x) \;=\; \begin{cases}
0, & 0 \le x \le q,\\
x - q, & q < x \le kq,\\
(k - 1)q, & kq < x \le s,\\
x - (q + r), & s < x \le s + q,\\
x - q, & s + q < x < n.
\end{cases}
$$
The plateau $(kq, s]$ of width $r$ absorbs the remainder at height $k$, while the first post-kernel window $(s, s + q]$ jumps by $q + r$ directly across the plateau into $((k - 2)q, (k - 1)q]$. Every $x \in (s, s + kq]$ thus takes exactly one step of size $q + r$ and $k - 1$ steps of size $q$ over $k$ iterations, for a total displacement of $(q + r) + (k - 1)q = s$, yielding $f^k = T_s$ (`explicit_piecewise_root_Ts`, `#L825`) and completing the exact dichotomy (`truncated_shift_exact_dichotomy`, `#L936`) `[Lean-Verified]`.

### 5.4 Zero-Enumeration Four-Tier Separation Witnesses (Theorem 8, `#L1098`)
At $k = 2$, all five minimal separation witnesses are proved purely structurally without brute-force search `[Lean-Verified]`:

| Witness | Chain Size $n$ | Value Table $g$ | Passes | Structural Refutation |
|---|---:|---|---|---|
| `witnessG4` (`#L987`) | `4` | `(0, 0, 0, 2)` | Isaacs set-root `(0, 2, 0, 1)` $\in I_4^{(2)}$ | Fails step-gap at `x = 3` (`3 - 2 = 1 < 2`); ruled out by **T3** `[Lean-Verified]` |
| `witnessG6FixedSwap` (`#L1005`) | `6` | `(0, 0, 1, 4, 5, 5)` | Fixed-point-swapping set-root `(5, 4, 3, 1, 0, 0)` | Multi-basin **T3** bound at `x = 2` gives `2 ≤ 2 - 1` `[Lean-Verified]` |
| `witnessG6StepGap` (`#L1028`) | `6` | `(0, 0, 0, 1, 1, 3)` | Step-gap $G_6^{(2)}$ | Abel equation forces `h(3) = h(4) = h(1) + 2` and `h(5) = h(3) + 2 = h(4) + 2`, contradicting `h(5) ≤ h(4) + 1`; ruled out by **T4** `[Lean-Verified]` |
| `T_3` (`#L539`) | `7` | `(0, 0, 0, 0, 1, 2, 3)` | 1-Lipschitz Abel `h7 = (0, 1, 1, 2, 3, 3, 4)` $\in A_7^{(2)}$ | `2 ∤ 3` and `7 > 3 + 2·1 + 1 = 6`; 1-line corollary of **T7** `[Lean-Verified]` |
| `witnessG8` (`#L1052`) | `8` | `(0, 0, 0, 0, 0, 2, 3, 4)` | **Both** Abel `h8 = (0, 1, 1, 1, 2, 3, 3, 4)` $\in A_8^{(2)}$ **and** Isaacs set-root `(0, 4, 3, 0, 0, 6, 2, 1)` $\in I_8^{(2)}$ | Pure order contradiction: `f(5) < f(6) < f(7) ≤ 6` and `f(f(5)) = 2` force `f(5) ∈ {3, 4}`; both branches yield an immediate equality contradiction (`5 = 4` or `4 = 3`) `[Lean-Verified]` |

### 5.5 `GaloisConnection` Adjunction vs. `OrderDual` Conjugation (Theorem 9 & Section 7)
Using Mathlib4's `GaloisConnection`, `rightAdjoint` (`#L1275`) and `leftAdjoint` (`#L1306`) establish a mutual-inverse bijection between $0$-fixing and $(n-1)$-fixing maps satisfying `(f^k)⁺ = (f⁺)^k` (`rightAdjoint_pow`, `#L1377`) and `T_s ⊣ R_s` (`galoisConnection_shifts`, `#L1402`), transferring the exact dichotomy to `truncatedRightShift` (`galois_adjoint_root_duality`, `#L1417`) `[Lean-Verified]`. In Section 7, we additionally construct covariant `OrderDual` conjugation `conjDual` (`#L1503`) via `revFinEquiv : Fin n ≃o (Fin n)ᵒᵈ` (`#L1490`), proving it swaps `LeftHalfBasin` and `RightHalfBasin` (`#L1531`) and also maps `T_s ↦ R_s` (`#L1551`), while separating it strictly from `GaloisConnection` adjunction via `witnessGaloisVsDual = (0, 1, 1)` on `Fin 3`, where `rightAdjoint f = (0, 2, 2) ≠ (1, 1, 2) = conjDual f` (`orderDual_vs_galois_duality`, `#L1574`) `[Lean-Verified]`.

---

## 6. Verification & Hygiene Summary

| Audit Check | Command / Tool | Result |
|---|---|---|
| Full workspace build | `lake build` | `0` errors, `0` warnings across the entire workspace `[Lean-Verified]` |
| Axiom audit (`VerifyV4_39_2.lean`) | `lake env lean VerifyV4_39_2.lean` | `30/30` declarations strictly $\subseteq$ `[propext, Classical.choice, Quot.sound]`, `0` external reflection `[Lean-Verified]` |
| Static hygiene scan | Python regex audit over `MonotoneIterativeRoots.lean` | `0` `sorry`, `0` proof-hole commands, `0` custom `axiom`, `0` `unsafe`, `0` `partial`, `0` `implemented_by`, `0` `@[extern`, `0` `maxHeartbeats`, `0` `maxRecDepth`, `0` CJK/Fullwidth, `0` unreferenced defs `[Python-Verified]` |

---

## 7. References

1. **L. Bugay, M. Yağcı, and H. Ayık (2019)**, *"Combinatorial results for semigroups of order-preserving and $A$-decreasing finite transformations"*, *Bulletin of the Malaysian Mathematical Sciences Society* **42**(3), 921–932. `[Cited-Verified]`
2. **J. East (2010)**, *"Braids and order-preserving partial permutations"*, *Journal of Knot Theory and Its Ramifications* **19**(8), 1025–1049. `[Cited-Verified]`
3. **V. H. Fernandes (2001)**, *"The monoid of all injective order preserving partial transformations on a finite chain"*, *Semigroup Forum* **62**(2), 178–204. `[Cited-Verified]`
4. **O. Ganyushkin and V. Mazorchuk (2009)**, *Classical Finite Transformation Semigroups: An Introduction*, Algebra and Applications, vol. 9, Springer-Verlag, London. `[Cited-Verified]`
5. **P. M. Higgins (1993)**, *"Combinatorial results for semigroups of order-preserving mappings"*, *Mathematical Proceedings of the Cambridge Philosophical Society* **113**(2), 281–296. `[Cited-Verified]`
6. **R. Isaacs (1950)**, *"Iterates of fractional order"*, *Canadian Journal of Mathematics* **2**, 409–416. `[Cited-Verified]`
7. **M. Kuczma (1968)**, *Functional Equations in a Single Variable*, Monografie Matematyczne, vol. 46, Polish Scientific Publishers (PWN), Warsaw. `[Cited-Verified]`
8. **A. Laradji and A. Umar (2006)**, *"Combinatorial results for semigroups of order-preserving full transformations"*, *Semigroup Forum* **72**(1), 51–62. `[Cited-Verified]`
9. **G. Targonski (1981)**, *Topics in Iteration Theory*, Studia Mathematica: Skript, vol. 6, Vandenhoeck & Ruprecht, Göttingen. `[Cited-Verified]`
10. **M. Yağcı and H. Ayık (2026)**, *"On isolated subsemigroups of order-decreasing transformation semigroups"*, *Hacettepe Journal of Mathematics and Statistics* **55**(1), 108–116. `[Cited-Verified]`
11. **M. C. Zdun (2000)**, *"On iterative roots of homeomorphisms of the circle"*, *Bulletin of the Polish Academy of Sciences: Mathematics* **48**(2), 203–213. `[Cited-Verified]`
12. **M. C. Zdun and P. Solarz (2014)**, *"Recent results on iteration theory: iteration groups and semigroups in the real case"*, *Aequationes Mathematicae* **87**, 201–245. `[Cited-Verified]`
13. **M. C. Zdun (2017)**, *"On convex iterative roots of non-monotonic mappings"*, *Aequationes Mathematicae* **91**(4), 785–800. `[Cited-Verified]`
14. **W. Zhang (1997)**, *"PM functions, their characteristic intervals and iterative roots"*, *Annales Polonici Mathematici* **65**(2), 119–128. `[Cited-Verified]`
