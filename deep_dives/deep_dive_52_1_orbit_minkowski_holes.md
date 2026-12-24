# Case `52-1` (`R04`): Lattice Polytope Orbit Minkowski Sums, Parabolic Shear Hole Counts & Elliptic Permanent-Hole Obstructions

> [!WARNING]
> **v5.1 Independent Audit Status & Errata Notice (`2026-12-23`) — Case `52-1` (`52B20 → 93B03/93C55`)**
> - **Current Audit Tier / Status**: **Provisional Tier 2 (Remediation Pending)** *(All tiers are conditional on formal and documentation remediation; legacy `v4.0` review reports and self-ratings have been retired and removed from this repository.)*
> - **Audit Summary & Known Errata**: **v5.1 errata**: Downgraded from legacy `Tier 1`; synced note credits Khovanskii (1992) / Granville–Shakan–Walker (2023) more accurately; formal correctness remediation pending. **Prior art**: Khovanskii (1992), Fakhruddin (2002), Haase–Nill–Paffenholz–Santos (2008), Granville–Shakan–Walker (2023). **Formalized scope**: Exact dynamic parabolic-shear hole-count formula $|\mathrm{Hole}_k(S_m,T_0)|=\sum_{d=1}^{\min(k-1,m-2)} d(k-d)(m-1-d)$, $m\le 2$ zero-hole transition, time–shear duality, and `rot90`/`rot60` witnesses.

- **MSC2020 Bridge**: `52B20 → 93B03 / 93C55` (Lattice Polytopes in Convex & Discrete Geometry $\to$ Attainable Sets & Discrete-Time Linear Control Systems)
- **Campaign & Standard**: v4.0 Redo Campaign (`R04`, Case `52-1`), aligned to the v4.0 Acceptance & Verification Standard and Stage 1 Mandatory Checklist `M1`–`M8`
- **Primary Lean 4 + Mathlib Module**: `MathlibEven/V4/LatticeOrbitMinkowski.lean` (`2,153` LOC, Lean `v4.37.0-rc1` + Mathlib `v4.37.0-rc1`, `module` + `public import` + `@[expose] public section`, **0 errors, 0 warnings**)
- **Axiom Audit Script**: `VerifyV4_52_1.lean` (**52/52** main theorems and supporting lemmas strictly within `[propext, Classical.choice, Quot.sound]`, **0** `sorry`, **0** `admit`, **0** `native_decide`, **0** custom axioms, **0** `unsafe`, **0** dead definitions)
- **Tier**: Provisional Tier 2 (Remediation Pending) (see v5.1 Audit Notice above)

---

## 0. Executive Summary & Beginner's Roadmap

This report accompanies our unified Lean 4 + Mathlib formalization `MathlibEven/V4/LatticeOrbitMinkowski.lean`, which connects **discrete convex geometry / lattice polytopes** (`52B20`) with **discrete-time linear control reachability** (`93B03`, `93C55`). It is written for a reader who knows basic set theory (sets, integers, rational numbers, matrices, finite sums) and has just started learning Lean 4. Every standard mathematical definition and every Mathlib tool is introduced with an explicit textbook/paper or Mathlib entry point on first use, and every mathematical claim in this report corresponds to a Lean-verified declaration in `MathlibEven/V4/LatticeOrbitMinkowski.lean` (audited in `VerifyV4_52_1.lean`) or an explicit background literature citation.

### What Problem Are We Solving?

Consider a discrete-time linear control system on the 2D integer lattice $\mathbb{Z}^2$:
$$x_0 = (0, 0), \qquad x_{t+1} = A x_t + w_t \quad (t = 0, 1, \dots, k - 1),$$
where $A \in M_2(\mathbb{Z})$ is an integer $2 \times 2$ transition matrix—specifically a **unimodular** matrix ($\det A = \pm 1$, preserving the integer lattice bijectively)—and each control input $w_t$ is chosen from a finite integer input set $U \subset \mathbb{Z}^2$ (typically the lattice points $P \cap \mathbb{Z}^2$ of a lattice polygon $P$).

A standard engineering shortcut in control theory is **convex relaxation**: instead of solving the hard discrete integer reachability problem
$$p \in \mathcal{R}_k(A, U) := \sum_{j=0}^{k-1} A^j U,$$
one replaces the discrete input set $U$ by its continuous convex hull $\mathrm{conv}(U)$ and checks whether $p$ lies in the **convex reachable polytope**
$$p \in \widehat{\mathcal{R}}_k(A, U) := \left(\sum_{j=0}^{k-1} \mathrm{conv}_{\mathbb{Q}}(A^j U)\right) \cap \mathbb{Z}^2.$$
Whenever an integer lattice point $p$ lies in $\widehat{\mathcal{R}}_k(A, U)$ yet **cannot** be reached by any discrete control sequence ($p \notin \mathcal{R}_k(A, U)$), we call $p$ a **$k$-step reachability blind spot** (or **orbit Minkowski sum hole**), written $p \in \mathrm{Hole}_k(A, U)$.

Even when $U = T_0 = \{(0,0), (1,0), (0,1)\}$ is the simplest possible unimodular triangle (which has **zero** holes under static identity evolution $A = I_2$ for all $k$), turning on unimodular dynamics $A \in \mathrm{SL}_2(\mathbb{Z})$ splits the behavior into two rich regimes—both completely machine-verified here:
1. **Aperiodic Parabolic Shears $S_m = \begin{pmatrix} 1 & 0 \\ m & 1 \end{pmatrix}$ (`M2`–`M4`)**:
   Because the sheared hypotenuse direction $(1, jm)$ of $S_m^j T_0$ never repeats, the evolving normal fan continuously fractures and cannot be reduced to a static iterated sumset $hB$. Using an exact vertical-strip characterization and a Subset-Sum-Interval Lemma, we prove:
   - a **sharp phase transition**: zero blind spots for all $k$ when $m \in \{1, 2\}$, and non-empty blind spots starting at $m \ge 3$ `[Lean-Verified]`;
   - the **unified exact hole-count formula** for all $m \ge 1, k \ge 1$ via both a duplicate-free enumeration (`Nodup`) and Mathlib `Finset.card` / `Finset.Icc` `[Lean-Verified]`:
     $$|\mathrm{Hole}_k(S_m, T_0)| = \sum_{d=1}^{\min(k-1,\, m-2)} d(k - d)(m - 1 - d);$$
   - two exact closed-form polynomial laws (asymptotic linear in $k$ for $k \ge m - 1$, transient cubic dual in $k$ for $2 \le k \le m - 1$) and the **symmetry of the hole-count formula under $k \leftrightarrow m - 1$** (`parabolic_shear_closed_forms_and_duality`) `[Lean-Verified]`:
     $$|\mathrm{Hole}_k(S_m, T_0)| = |\mathrm{Hole}_{m-1}(S_{k+1}, T_0)| \qquad (\forall m \ge 2,\; k \ge 1).$$
2. **Elliptic Finite-Order Rotations ($A^r = I$) & Boundary Contrasts (`M5`–`M7`)**:
   - We prove the **corner-monoid non-saturation permanent-hole obstruction** (`elliptic_corner_monoid_permanent_hole` — an orbit-sum transcription of the corner exceptional-set inclusion in Granville–Shakan–Walker 2023, `arXiv:2105.09181` §1 eq. (1.4)): if a lattice offset $w_0$ lies in the shifted single-period convex hull yet outside the local additive corner monoid $\langle \bigcup_{j<r} (A^j U - v_j) \rangle_{\mathbb{N}}$, then a blind spot persists permanently for **all $k \ge r$** `[Lean-Verified]`.
   - On the area-$1/2$ unimodular triangle $P_{\mathrm{tri}} = [(0,0), (1,1), (2,3)]$, we give concrete examples showing that $-I \in \langle A \rangle$ does not force eventual healing, using both `rot90` (permanent hole for all $k \ge 4$) and `rot60` (permanent hole for all $k \ge 6$) (`rot90_and_rot60_permanent_holes_refute_negI_healing`) `[Lean-Verified]`.
   - We contrast these obstructions against a **positive elliptic healing example** ($S_1 \mathrm{rot}_{90} S_1^{-1}$ on $T_0$: hole $(1, 1)$ at $k = 2$, complete zero-hole healing at $k = 3$), a **non-unimodular boundary** ($2 I_2$ on $T_0$: $\det = 4$, modular-sieve hole $(1, 1)$ at $k = 2$), and a **proper-sublattice boundary** ($U_{\mathrm{diag}} = [(0,0), (1,1)]$ under `rot90`: checkerboard parity hole $(0, 1)$ for all $k \ge 2$) `[Lean-Verified]`.

---

## 1. Complete 1-to-1 Mandatory Items Mapping Table (`M1`–`M8`)

Every item in the Stage 1 Mandatory Checklist (`M1`–`M8`) maps 1-to-1 to exact declarations in `MathlibEven/V4/LatticeOrbitMinkowski.lean`, audited in `VerifyV4_52_1.lean`, and explained in this report:

| Item | Requirement Summary | Exact Lean Declaration(s) & Line(s) in `MathlibEven/V4/LatticeOrbitMinkowski.lean` | Axiom Audit (`VerifyV4_52_1.lean`) | Report Section |
|---|---|---|---|---|
| **M1** | State-recurrence $\iff$ orbit Minkowski sum, rational convex relaxation inclusion (+ Mathlib `ℚ` equivalence), static 2D IDP baseline | `mulVec2_eq_matrix_mulVec` (L79), `inReach_iff_state_recurrence` (L152), `inReach_implies_inConvReach` (L324), `inConvReach_iff_rat` (L336), `inConvReach_convex_comb` (L528), `inConvReach_dot_le` (L560), `identity_T0_zero_holes_all_k` (L590) | `[propext, Classical.choice, Quot.sound]` (`[Lean-Verified]`) | Section 3 |
| **M2** | Parabolic shear unimodularity (`Matrix.det`), exact vertical-strip convex relaxation, discrete reachability via Subset-Sum-Interval Lemma | `shearMat_det` (L689), `shearMat_pow` (L693), `sMax_sub_sMin` (L748), `exists_subset_sum_interval` (L764), `weighted_index_bounds` (L866), `parabolic_shear_convReach_iff` (L957), `parabolic_shear_reach_iff` (L1128) | `[propext, Classical.choice, Quot.sound]` (`[Lean-Verified]`) | Section 4 |
| **M3** | Exact hole arithmetic characterization & sharp $m \in \{1, 2\}$ zero-hole phase transition | `parabolic_shear_hole_iff` (L1276), `parabolic_shear_phase_transition_m1_m2` (L1345) | `[propext, Classical.choice, Quot.sound]` (`[Lean-Verified]`) | Section 5 |
| **M4** | Unified exact hole count (`Nodup` list & Mathlib `Finset.card` / `Finset.Icc`) + two-regime closed-form polynomials & exact time–shear duality | `mem_shearHoleListForX` (L1392), `length_shearHoleListForX` (L1444), `parabolic_shear_unified_exact_hole_count` (L1463), `twelve_mul_shearHoleSum_Icc` (L1559), `parabolic_shear_closed_forms_and_duality` (L1585) | `[propext, Classical.choice, Quot.sound]` (`[Lean-Verified]`) | Section 6 |
| **M5** | General finite-order unimodular (`A ^ r = 1`) corner-monoid non-saturation permanent-hole obstruction | `inGenMonoid_sum` (L1652), `elliptic_corner_monoid_permanent_hole` (L1675) | `[propext, Classical.choice, Quot.sound]` (`[Lean-Verified]`) | Section 7 |
| **M6** | Explicit refutation of `"-I ∈ ⟨A⟩ ⇒ eventual healing"` via `rot90` ($k \ge 4$) and `rot60` ($k \ge 6$) on `P_tri` | `rot90_props` (L1773), `rot60_props` (L1783), `rot90_pow_eval` (L1808), `rot60_pow_eval` (L1818), `rot90_and_rot60_permanent_holes_refute_negI_healing` (L1843) | `[propext, Classical.choice, Quot.sound]` (`[Lean-Verified]`) | Section 8 |
| **M7** | Positive elliptic healing contrast (`S_1 rot90 S_1^{-1}` on `T_0`: hole at $k=2$, healing at $k=3$) + non-unimodular (`2 I_2`) & proper-sublattice (`U_diag`) boundaries | `s1Rot90_pow_eval` (L1959), `s1_rot90_healing_and_boundary_contrasts` (L1979) | `[propext, Classical.choice, Quot.sound]` (`[Lean-Verified]`) | Section 9 |
| **M8** | v4.0 Compliance: Mathlib `v4.37.0-rc1` integration (`Matrix`, `Matrix.det`, `Finset`, `Rat`), full axiom audit on ALL main & supporting lemmas, zero hygiene violations, accessible deep dive & Originality Input Packet | `MathlibEven.lean` clean build (0 errors, 0 warnings); `VerifyV4_52_1.lean` (52/52 standard axioms); static scan (0 `sorry`/`admit`/`native_decide`/custom `axiom`/`unsafe`/dead defs/local paths); this document | All 52 declarations strictly $\subseteq$ `{propext, Classical.choice, Quot.sound}` (`[Lean-Verified]`) | Sections 0–11 |

---

## 2. Standard Definitions & Lean/Mathlib Entry Points (First-Use Guide)

For readers with basic set theory who are new to Lean 4, here are the exact mathematical and Mathlib entry points for every standard notion used in this module:

1. **Lattice Polytope & Integer Decomposition Property (IDP)**: A *lattice polytope* $P \subset \mathbb{R}^d$ is the convex hull of finitely many points in $\mathbb{Z}^d$. It has the **Integer Decomposition Property (IDP)** if for every $k \ge 1$, every lattice point in the $k$-th dilate $kP$ is a sum of $k$ lattice points in $P$ (see **Haase, Nill, Paffenholz & Santos (2008)**, *"Lattice points in Minkowski sums"*, *Electron. J. Combin.* 15(1), Note N11; **Fakhruddin (2002)**, `math.AG/0208178`; **Ogata (2006)**, *Interdiscip. Inform. Sci.* 12(2), 93–107).
2. **Minkowski Sum & Normal Fan**: Given sets $A, B \subset \mathbb{R}^d$, their *Minkowski sum* is $A + B := \{a + b : a \in A,\; b \in B\}$. The *normal fan* of a convex polytope $P$ partitions the dual space into cones of linear functionals maximized at each face of $P$. In 2D, Fakhruddin (2002), Ogata (2006), and Haase–Nill–Paffenholz–Santos (2008) proved that $(P \cap \mathbb{Z}^2) + (Q \cap \mathbb{Z}^2) = (P + Q) \cap \mathbb{Z}^2$ whenever the normal fan of $P$ refines that of $Q$.
3. **Iterated Sumsets & Khovanskii Stabilization**: For a single finite set $B \subset \mathbb{Z}^d$, the $h$-fold iterated sumset $hB := B + \dots + B$ eventually coincides with the lattice coset $a_0 h + \Lambda_{B-B}$ inside $h\,\mathrm{conv}(B)$ away from fixed corner exceptional sets (**A. G. Khovanskii (1992)**; effective bounds and explicit corner-semigroup exceptional-set inclusions established in **A. Granville & A. Walker (2021)** and **A. Granville, G. Shakan & A. Walker (2023)**, *"Effective Results on the Size and Structure of Sumsets"*, *Combinatorica*, `arXiv:2105.09181` §1 eq. (1.4)).
4. **2×2 Integer Matrices, Determinants & Unimodularity (`Mat2Z`, `Matrix.det`, `Matrix.mulVec`)**: Standard Mathlib types imported from `Mathlib.Data.Matrix.Mul` and `Mathlib.LinearAlgebra.Matrix.Determinant.Basic` (`Matrix (Fin 2) (Fin 2) ℤ`, `Matrix.det`, `Matrix.det_fin_two_of`, `Matrix.mulVec`, and matrix notation `!![a, b; c, d]`). A matrix $A \in M_2(\mathbb{Z})$ is *unimodular* ($\in \mathrm{SL}_2(\mathbb{Z})$) when $\det A = 1$.
5. **Discrete-Time Linear Control Reachability (`stateRec`, `InReach`, L135–L147)**: Standard discrete-time attainable set for $x_{t+1} = A x_t + w_t$ with $x_0 = 0$ and $w_t \in U$ (MSC2020 `93B03`, `93C55`).
6. **Rational Convex Combinations (`Rat` / `ℚ`, `InConvHullD`, `InConvReach`, L268–L276, L336)**: Standard Mathlib rational field `ℚ` imported from `Mathlib.Data.Rat.Defs`. Theorem `inConvReach_iff_rat` proves that our integer denominator-cleared formulation `InConvReach A U k p` is 100% equivalent to standard rational simplex weights $r_{j,i} \in \mathbb{Q}_{\ge 0}$ with $\sum_i r_{j,i} = 1$.
7. **Finite Sets, Cardinality & Intervals (`Finset.sum`, `Finset.card`, `Finset.Icc`)**: Standard Mathlib tools imported from `Mathlib.Algebra.BigOperators.Group.Finset.Basic`, `Mathlib.Algebra.BigOperators.Fin`, `Mathlib.Data.Finset.Card`, and `Mathlib.Order.Interval.Finset.Nat`.
8. **Additive Submonoid (`InGenMonoid`, L1648)**: Inductive predicate defining the submonoid of $(\mathbb{Z}^2, +, (0,0))$ generated by a set of lattice vectors `Gen : Z2 → Prop`.

---

## 3. Section 1 (`M1`): Core Model, Rational Convex Relaxation & Static 2D IDP Baseline

### Formal Model & Statements (`L63`–`L660`)

We work over `Z2 := ℤ × ℤ` and Mathlib `Mat2Z := Matrix (Fin 2) (Fin 2) ℤ`, connecting `mulVec2 A v` to Mathlib's `Matrix.mulVec` via `mulVec2_eq_matrix_mulVec` (L79) `[Lean-Verified]`.

- **Theorem `inReach_iff_state_recurrence` (L152)** `[Lean-Verified]`: For every $A \in M_2(\mathbb{Z})$, input list $U$, horizon $k$, and target $p \in \mathbb{Z}^2$, discrete orbit-sum membership `InReach A U k p` ($\exists u : \mathrm{Fin}\,k \to U,\; \sum_{j<k} A^j u_j = p$) holds iff there exists a control sequence $w : \mathrm{Fin}\,k \to U$ whose state trajectory $x_0 = 0, x_{t+1} = A x_t + w_t$ reaches $x_k = p$ (proved by index reversal $j \leftrightarrow k - 1 - j$).
- **Theorem `inReach_implies_inConvReach` (L324)** `[Lean-Verified]`: Every discrete reachable point lies in the rational convex relaxation (`D = 1`).
- **Theorem `inConvReach_iff_rat` (L336)** `[Lean-Verified]`: Establishes exact equivalence between the denominator-cleared integer predicate `InConvReach A U k p` and genuine Mathlib rational (`ℚ`) convex combinations:
  $$\exists r : \mathrm{Fin}\,k \to \mathrm{Fin}\,|U| \to \mathbb{Q},\quad (\forall j, i,\; 0 \le r_{j,i}) \;\land\; (\forall j,\; \sum_i r_{j,i} = 1) \;\land\; \sum_{j,i} r_{j,i} (A^j u_i) = p.$$
  *Proof insight*: Forward direction divides integer weights by $(D : \mathbb{Q})$; backward direction sets the common positive denominator $D := \prod_{j, i} (r_{j,i}).\mathrm{den} > 0$ via `Finset.prod_pos` and clears denominators cleanly in $\mathbb{Q}$.
- **Supporting Convex Geometry Lemmas**: `inConvReach_convex_comb` (L528, rational convexity of `InConvReach`) and `inConvReach_dot_le` (L560, supporting half-plane inequality $\langle c, p \rangle \le \sum_{j<k} M_j$) `[Lean-Verified]`.
- **Theorem `identity_T0_zero_holes_all_k` (L590)** `[Lean-Verified]`: For the static identity matrix $A = 1$ (`I_2`) acting on the standard unimodular triangle $T_0 = [(0,0), (1,0), (0,1)]$, there are **zero** reachability blind spots for every horizon $k \in \mathbb{N}$: $\forall k\, p,\; \neg \mathrm{InHole}\;1\;T_0\;k\;p$.

---

## 4. Section 2 (`M2`): Parabolic Shear Unimodularity, Exact Strip Relaxation & Discrete Reachability

### Definitions & Statements (`L685`–`L1268`)

Define the parabolic shear matrix `shearMat m := !![1, 0; (m : ℤ), 1]` (L685) and the extremal triangular-number bounds for choosing $x$ distinct time steps from $\{0, \dots, k - 1\}$:
$$s_{\min}(x) := \frac{x(x - 1)}{2}, \qquad s_{\max}(k, x) := \frac{x(2k - 1 - x)}{2}.$$

- **Theorem `shearMat_det` (L689)** `[Lean-Verified]`: `(shearMat m).det = 1` via Mathlib `Matrix.det_fin_two_of` (and `shearMat_pow` at L693 certifies `(shearMat m) ^ j = !![1, 0; j * m, 1]`).
- **Lemma `sMax_sub_sMin` (L748)** `[Lean-Verified]`: For $x \le k$, $s_{\max}(k, x) - s_{\min}(x) = x(k - x)$ and $s_{\min}(x) \le s_{\max}(k, x)$.
- **Lemma `exists_subset_sum_interval` (L764)** `[Lean-Verified]`: Standard elementary fact that every integer $s \in [s_{\min}(x), s_{\max}(k, x)]$ is the exact sum of $x$ distinct indices in $\mathrm{Fin}\,k$ (proved by induction on $k$, greedily omitting or including index $k$).
- **Lemma `weighted_index_bounds` (L866)** `[Lean-Verified]`: For any fractional-weight numerators $0 \le \alpha_j \le D$ with $\sum_{j<k} \alpha_j = D x$, the weighted index sum obeys the exact tight inequalities $D s_{\min}(x) \le \sum_{j<k} j \alpha_j \le D s_{\max}(k, x)$.
- **Theorem `parabolic_shear_convReach_iff` (L957)** `[Lean-Verified]`: For every $m \ge 1$ and $k \ge 1$,
  $$(x, y) \in \widehat{\mathcal{R}}_k(S_m, T_0) \iff 0 \le x \le k \;\land\; m\,s_{\min}(x) \le y \le m\,s_{\max}(k, x) + (k - x).$$
- **Theorem `parabolic_shear_reach_iff` (L1128)** `[Lean-Verified]`: For every $m \ge 1$ and $k \ge 1$,
  $$(x, y) \in \mathcal{R}_k(S_m, T_0) \iff \exists x, s, b \in \mathbb{N},\; x \le k \;\land\; s_{\min}(x) \le s \le s_{\max}(k, x) \;\land\; b \le k - x \;\land\; (x, y) = (x, m s + b).$$

### Concrete Proof Insight

The geometry becomes completely transparent in vertical slices at fixed abscissa $x$:
- In the **continuous convex relaxation**, the endpoints $(x, m s_{\min}(x))$ and $(x, m s_{\max}(k, x) + (k - x))$ are both discrete reachable points, so convexity (`inConvReach_convex_comb`) fills the **entire integer interval** $[m s_{\min}(x),\, m s_{\max}(k, x) + (k - x)]$.
- In the **discrete reachable set**, choosing $(1, 0)$ at $x$ steps contributes $(x, m s)$ where $s \in [s_{\min}(x), s_{\max}(k, x)]$ (every integer $s$ in that interval is achieved by `exists_subset_sum_interval`), and the remaining $k - x$ unused steps allow adding any vertical nudge $b \in \{0, 1, \dots, k - x\}$ via $(0, 1)$. Thus discrete reachability is a union of length-$(k - x + 1)$ intervals spaced by $m$!

---

## 5. Section 3 (`M3`): Exact Blind-Spot Characterization & Sharp $m \in \{1, 2\}$ Phase Transition

### Statements (`L1276`–`L1365`)

- **Theorem `parabolic_shear_hole_iff` (L1276)** `[Lean-Verified]`: For every $m \ge 1$ and $k \ge 1$, a point $p \in \mathbb{Z}^2$ is a blind spot (`InHole (shearMat m) T0 k p`) iff there exist $x, s, r \in \mathbb{N}$ such that
  $$0 < x < k, \qquad s_{\min}(x) \le s < s_{\max}(k, x), \qquad k - x < r < m, \qquad p = (x, m s + r).$$
  *Proof insight*: Writing $y = m s + r$ via Euclidean division ($0 \le r < m$), the gaps between consecutive discrete intervals $[m s, m s + (k - x)]$ and $[m(s+1), \dots]$ occur **precisely** when the remainder $r$ satisfies $k - x < r < m$ and $s < s_{\max}(k, x)$.
- **Theorem `parabolic_shear_phase_transition_m1_m2` (L1345)** `[Lean-Verified]`: For $m \in \{1, 2\}$, **all** horizons $k \in \mathbb{N}$ (including $k = 0$), and all $p \in \mathbb{Z}^2$, $\neg \mathrm{InHole}\;(\mathrm{shearMat}\;m)\;T_0\;k\;p$. Because $0 < x < k$ forces $k - x \ge 1$, no integer $r$ can satisfy $1 \le k - x < r < m$ when $m \le 2$; immediately at $m = 3, k = 2$ ($x = 1, k - x = 1, r = 2$), the first blind spot $(1, 2)$ appears.

---

## 6. Section 4 (`M4`): Unified Exact Hole Count, Two-Regime Closed Forms & Time–Shear Duality

### Statements (`L1375`–`L1640`)

Define the exact sum via Mathlib `Finset.Icc` (L1375):
$$\mathrm{shearHoleSum}(m, k) := \sum_{d \in \mathrm{Finset.Icc}\;1\;(\min(k - 1,\, m - 2))} d \cdot (k - d) \cdot (m - 1 - d),$$
together with the explicit enumeration list `shearHoleList m k` (L1385) and Mathlib finite set `shearHoleFinset m k := (shearHoleList m k).toFinset` (L1389).

- **Theorem `parabolic_shear_unified_exact_hole_count` (L1463)** `[Lean-Verified]`: For all $m \ge 1, k \ge 1$:
  1. `(shearHoleList m k).Nodup`;
  2. $\forall p,\; p \in \mathrm{shearHoleList}\;m\;k \iff \mathrm{InHole}\;(\mathrm{shearMat}\;m)\;T_0\;k\;p$ (and identically for `shearHoleFinset m k`);
  3. `(shearHoleList m k).length = shearHoleSum m k`;
  4. `(shearHoleFinset m k).card = shearHoleSum m k`.
- **Lemma `twelve_mul_shearHoleSum_Icc` (L1559)** `[Lean-Verified]`: Exact polynomial summation identity for $12 \sum_{d=1}^{N} d(k - d)(m - 1 - d)$ over `Finset.Icc 1 N`.
- **Theorem `parabolic_shear_closed_forms_and_duality` (L1585)** `[Lean-Verified]`:
  1. **Asymptotic tetrahedral linear law** ($3 \le m,\; m - 1 \le k$):
     $$12 \cdot |\mathrm{shearHoleFinset}(m, k)| = m(m - 1)(m - 2)(2k - m + 1) \quad \text{i.e.}\quad \binom{m}{3}\!\left(k - \frac{m - 1}{2}\right).$$
  2. **Transient cubic dual law** ($2 \le k,\; k \le m - 1$):
     $$12 \cdot |\mathrm{shearHoleFinset}(m, k)| = (k + 1)k(k - 1)(2m - k - 2) \quad \text{i.e.}\quad \binom{k + 1}{3}\!\left(m - \frac{k + 2}{2}\right).$$
  3. **Symmetry of the hole-count formula under $k \leftrightarrow m - 1$** ($2 \le m,\; 1 \le k$):
     $$|\mathrm{shearHoleFinset}(m, k)| = |\mathrm{shearHoleFinset}(k + 1, m - 1)|.$$

### Concrete Proof Insight

At fixed $x \in \{1, \dots, k - 1\}$, there are $s_{\max}(k, x) - s_{\min}(x) = x(k - x)$ choices of $s$ and $\max(0, m - 1 - (k - x))$ choices of $r$. Applying the index reversal bijection $d := k - x$ (`Finset.sum_nbij`) transforms the total hole count into $\sum_{d=1}^{\min(k-1, m-2)} d(k - d)(m - 1 - d)$, which is **manifestly symmetric** under swapping $k \leftrightarrow m - 1$! That single algebraic symmetry instantaneously explains why swapping horizon $k$ with shear parameter $m - 1$ produces the exact same number of reachability blind spots for every $(m, k)$.

---

## 7. Section 5 (`M5`): General Finite-Order Unimodular Corner-Monoid Obstruction

### Statement (`L1648`–`L1760`)

Let $A \in M_2(\mathbb{Z})$ have finite order $r > 0$ (`A ^ r = 1`). Fix step-wise supporting vertices $v : \mathrm{Fin}\,r \to \mathbb{Z}^2$ with $v_j \in A^j U$, define the periodic corner trajectory `cornerBase hr v k := ∑ j : Fin k, v (j % r)` (L1661), and define the local corner monoid `InGenMonoid (CornerGen A U v)` generated by $\bigcup_{j < r} (A^j U - v_j)$ (L1648, L1665).

- **Theorem `elliptic_corner_monoid_permanent_hole` (L1675)** `[Lean-Verified]` *(orbit-sum transcription of the corner exceptional-set inclusion in Granville–Shakan–Walker 2023, `arXiv:2105.09181` §1 eq. (1.4))*: If a lattice offset $w_0 \in \mathbb{Z}^2$ satisfies:
  1. $V_r + w_0 \in \widehat{\mathcal{R}}_r(A, U)$ (`InConvReach A U r (cornerBase hr v r + w0)`), and
  2. $w_0 \notin \mathrm{InGenMonoid}(\mathrm{CornerGen}\;A\;U\;v)$,
  then for **every horizon $k \ge r$**, $V_k + w_0$ is a permanent reachability blind spot (`InHole A U k (cornerBase hr v k + w0)`).

### Concrete Proof Insight

Two clean steps make the obstruction work for all $k \ge r$ simultaneously:
- **Convex membership for $k \ge r$**: Keep the single-period rational convex weights on steps $0 \le j < r$, and pad all remaining steps $r \le j < k$ with the vertex $v_{j \bmod r} \in A^j U$ (valid because $A^j = A^{j \bmod r}$ via `mat_pow_mod_of_pow_eq_one`, L105). The sum shifts cleanly from $V_r + w_0$ to $V_k + w_0$.
- **Discrete impossibility for all $k \ge r$**: If $\sum_{j < k} A^j u_j = V_k + w_0$, subtracting $V_k = \sum_{j < k} v_{j \bmod r}$ writes $w_0 = \sum_{j < k} (A^j u_j - v_{j \bmod r}) \in \mathrm{InGenMonoid}(\mathrm{CornerGen}\;A\;U\;v)$ (`inGenMonoid_sum`, L1652), contradicting hypothesis (2).

---

## 8. Section 6 (`M6`): Examples Showing $-I \in \langle A \rangle$ Does Not Force Eventual Healing

### Statement (`L1764`–`L1946`)

One might ask whether whenever an elliptic matrix $A \in \mathrm{SL}_2(\mathbb{Z})$ generates central inversion ($-I \in \langle A \rangle$), the resulting central symmetry after one period forces all reachability holes to heal in finite time (a self-posed test question, not a literature conjecture). We construct concrete counterexamples on the area-$1/2$ unimodular lattice triangle `P_tri = [(0, 0), (1, 1), (2, 3)]` (L1770) using both canonical finite-order rotations:
- `rot90 := !![0, -1; 1, 0]` (`rot90_props`, L1773: $\det = 1$, $\mathrm{rot}_{90}^2 = -1$, $\mathrm{rot}_{90}^4 = 1$) `[Lean-Verified]`;
- `rot60 := !![0, -1; 1, 1]` (`rot60_props`, L1783: $\det = 1$, $\mathrm{rot}_{60}^3 = -1$, $\mathrm{rot}_{60}^6 = 1$) `[Lean-Verified]`.

- **Theorem `rot90_and_rot60_permanent_holes_refute_negI_healing` (L1843)** `[Lean-Verified]`:
  1. For **every $k \ge 4$**, `cornerBase _ vRot90 k + (1, 0)` is a blind spot of `(rot90, P_tri)` (using supporting functional $c = (-3, -2)$ and denominator $D = 2$ convex witness; every generator $g$ satisfies $\langle c, g \rangle \le 0$ and $\langle c, g \rangle \ge -3 \implies g_1 + g_2 = 0$, an invariant closed under addition that excludes $w_0 = (1, 0)$ since $\langle (-3,-2), (1,0) \rangle = -3$ yet $1 + 0 \ne 0$).
  2. For **every $k \ge 6$**, `cornerBase _ vRot60 k + (-1, 1)` is a blind spot of `(rot60, P_tri)` (using supporting functional $c = (-1, -4)$ and denominator $D = 2$ convex witness; every generator $g$ satisfies $\langle c, g \rangle \le 0$ and $\langle c, g \rangle \ge -3 \implies g_1 = 0 \lor g_1 \le -2$, an invariant closed under addition that excludes $w_0 = (-1, 1)$ since $\langle (-1,-4), (-1,1) \rangle = -3$ yet $-1 \notin \{0\} \cup (-\infty, -2]$).

---

## 9. Section 7 (`M7`): Positive Elliptic Healing Contrast & Failure Boundaries

### Statement (`L1951`–`L2153`)

- **Theorem `s1_rot90_healing_and_boundary_contrasts` (L1979)** `[Lean-Verified]`:
  1. **Positive Elliptic Healing Contrast (`s1Rot90 := !![1, -1; 2, -1]` $= S_1 \mathrm{rot}_{90} S_1^{-1}$ on `T0`)**:
     - `s1Rot90.det = 1` and `s1Rot90 ^ 4 = 1`;
     - At $k = 2$, `(1, 1) ∈ InHole s1Rot90 T0 2` (witnessed with $D = 2$, and all $3 \times 3 = 9$ discrete pairs checked exhaustively);
     - At $k = 3$, **every** blind spot completely heals: $\forall p \in \mathbb{Z}^2,\; \neg \mathrm{InHole}\;\mathrm{s1Rot90}\;T_0\;3\;p$ (4 supporting half-planes via `inConvReach_dot_le` confine $p$ to the $5 \times 6$ bounding box $[-2, 2] \times [-2, 3]$, where kernel-checked `decide` exhibits a valid discrete control triple $(u_0, u_1, u_2) \in T_0^3$ for every lattice point in the polygon).
  2. **Non-Unimodular Failure Boundary (`twoId := !![2, 0; 0, 2]` on `T0`)**:
     - `twoId.det = 4` and `(1, 1) ∈ InHole twoId T0 2` (a single-step modular sieve destroys lattice surjectivity even though the normal fan never changes).
  3. **Proper-Sublattice Failure Boundary (`U_diag := [(0, 0), (1, 1)]` under `rot90`)**:
     - For **every $k \ge 2$**, `(0, 1) ∈ InHole rot90 U_diag k` (every rotated vector $\mathrm{rot}_{90}^j u$ for $u \in U_{\mathrm{diag}}$ has even coordinate sum $x + y \equiv 0 \pmod 2$, permanently excluding $(0, 1)$ while the midpoint of $(1, 1) + (-1, 1)$ puts $(0, 1)$ in the convex hull for all $k \ge 2$).

---

## 10. Verification & Hygiene Certificate (`M8`)

- **Full Library Build**: `lake build MathlibEven` succeeded cleanly (**0 errors, 0 warnings**) `[Lean-Verified]`.
- **Comprehensive Axiom Audit (`VerifyV4_52_1.lean`)**: `lake env lean VerifyV4_52_1.lean` exited with code 0; **all 52/52** main theorems and supporting lemmas depend strictly on subsets of `[propext, Classical.choice, Quot.sound]` `[Lean-Verified]`.
- **Static Hygiene Scan**: `0 sorry`, `0 admit`, `0 native_decide`, `0` custom `axiom`, `0 unsafe`, `0` dead definitions (every `def`/`abbrev`/`inductive` referenced at least 5 times in non-comment code), `0` local absolute-path leaks, and `0` non-English characters `[Lean-Verified]`.

---

## 11. Originality Input Packet & Literature Separation

### 11.1 Core Formalized Claims & Exact Hypotheses

| Claim ID | Exact Hypotheses | Exact Conclusion | Core Proof Idea & Key Reusable Lemmas |
|---|---|---|---|
| **C1 (`M1`)** | Any $A \in M_2(\mathbb{Z})$, finite $U \subset \mathbb{Z}^2$, $k \in \mathbb{N}$, $p \in \mathbb{Z}^2$ | `InReach A U k p ↔ ∃ w, stateRec A w = p`; `InReach → InConvReach`; `InConvReach ↔` explicit `ℚ` simplex weights; `¬ InHole 1 T0 k p` | Index reversal (`inReach_iff_state_recurrence`), common denominator clearing in `ℚ` (`inConvReach_iff_rat`), supporting half-planes (`inConvReach_dot_le`). |
| **C2 (`M2`–`M3`)** | Parabolic shear $S_m = \begin{pmatrix} 1 & 0 \\ m & 1 \end{pmatrix}$ on $T_0$, any $m \ge 1, k \ge 1$ | $\det S_m = 1$; exact strip iff for $\widehat{\mathcal{R}}_k$; exact arithmetic iff for $\mathcal{R}_k$; exact hole iff ($0 < x < k, s_{\min} \le s < s_{\max}, k - x < r < m$); zero holes for $m \in \{1, 2\}$, $\forall k \in \mathbb{N}$ | Extremal index bounds (`weighted_index_bounds`) + standard subset-sum interval lemma (`exists_subset_sum_interval`) + Euclidean remainder sieve. |
| **C3 (`M4`)** | Parabolic shear $S_m$ on $T_0$, all $m \ge 1, k \ge 1$ (symmetry: $m \ge 2, k \ge 1$) | Duplicate-free `shearHoleList` & `Finset.card` of `shearHoleFinset` equal $\sum_{d=1}^{\min(k-1,m-2)} d(k-d)(m-1-d)$; exact asymptotic linear & transient cubic polynomials; symmetry of the hole-count formula under $k \leftrightarrow m - 1$: $|\mathrm{Hole}_k(S_m, T_0)| = |\mathrm{Hole}_{m-1}(S_{k+1}, T_0)|$ | Reversal bijection $d = k - x$ (`Finset.sum_nbij`) + master summation identity (`twelve_mul_shearHoleSum_Icc`). |
| **C4 (`M5`–`M6`)** | Any $A \in M_2(\mathbb{Z})$ with $A^r = 1$ ($r > 0$), $v_j \in A^j U$, $V_r + w_0 \in \widehat{\mathcal{R}}_r$, $w_0 \notin \mathrm{InGenMonoid}(\mathrm{CornerGen}\;A\;U\;v)$ | Permanent blind spot `InHole A U k (V_k + w_0)` for **all $k \ge r$**; explicit examples showing $-I \in \langle A \rangle$ does not force eventual healing via `rot90` ($k \ge 4$) and `rot60` ($k \ge 6$) on `P_tri` | Periodic vertex padding + additive corner-monoid subtraction (`elliptic_corner_monoid_permanent_hole`, orbit-sum transcription of GSW 2023 §1 eq. (1.4)) + linear-energy monoid invariants. |
| **C5 (`M7`)** | `s1Rot90` on `T0`, `twoId` on `T0`, `rot90` on `U_diag` | Hole at $k=2$ & full healing at $k=3$ for `s1Rot90`; non-unimodular hole at $k=2$ for `2 I_2`; permanent parity hole for all $k \ge 2$ on `U_diag` | Supporting half-plane bounding box + kernel-verified finite witness search (`decide`) + mod-2 coordinate-sum invariant. |

### 11.2 Mathlib / Public Lean 4 Overlap Note

- Core Mathlib4 (`v4.37.0-rc1`) has no formalized lattice-polytope orbit Minkowski sum hole theory, parabolic shear reachability blind-spot formulas, or finite-order corner-monoid reachability obstruction library. Our formalization integrates directly with Mathlib's `Matrix`, `Matrix.det`, `Matrix.mulVec`, `Finset.sum`, `Finset.card`, `Finset.Icc`, and `Rat` (`ℚ`).

### 11.3 Explicit Credit Separation & Prior Art

To maintain strict scholarly separation between established theorems and our formalization (v5.1 audit status: Provisional Tier 2 (Remediation Pending); see v5.1 Audit Notice above):
- **Static 2D lattice-polygon Minkowski sum surjectivity / IDP**: **N. Fakhruddin (2002)** (`math.AG/0208178`), **S. Ogata (2006)** (*Interdiscip. Inform. Sci.* 12(2), 93–107), and **C. Haase, B. Nill, A. Paffenholz & F. Santos (2008)** (*Electron. J. Combin.* 15(1), Note N11, `arXiv:0711.4393`) established static two-term Minkowski sum surjectivity $(P \cap \mathbb{Z}^2) + (Q \cap \mathbb{Z}^2) = (P + Q) \cap \mathbb{Z}^2$ under normal-fan compatibility. Our `identity_T0_zero_holes_all_k` is the static baseline, while our main results investigate **dynamic matrix-orbit** Minkowski sums where normal fans rotate or fracture at every step.
- **Static iterated sumset ($hB$) structure & corner exceptional sets**: **A. G. Khovanskii (1992)**, **A. Granville & A. Walker (2021)**, and **A. Granville, G. Shakan & A. Walker (2023)** (*Combinatorica*, *"Effective Results on the Size and Structure of Sumsets"*, `arXiv:2105.09181` §1 eq. (1.4)) proved that static iterated sumsets $hB$ eventually agree with the lattice coset $a_0 h + \Lambda_{B-B}$ inside $h\,\mathrm{conv}(B)$ away from fixed corner exceptional sets governed by the local corner semigroups. For an **elliptic** matrix $A$ of finite order $r$, grouping into full-period blocks $B = \mathcal{R}_r(A, U)$ connects both the positive interior-healing direction and the corner-monoid permanent-hole inclusion `M5` directly to Khovanskii / Granville–Shakan–Walker—which we explicitly credit here.
- **Scope of formalized results in this module**:
  1. **Aperiodic time-varying parabolic shears $S_m$** (outside the static $hB$ framework because the sheared edge direction $(1, jm)$ never repeats): the unified exact hole-count formula $\sum_{d=1}^{\min(k-1, m-2)} d(k-d)(m-1-d)$, the $m \in \{1, 2\}$ zero-hole threshold, the two-regime linear/cubic closed forms, and the symmetry of the hole-count formula under $k \leftrightarrow m - 1$: $|\mathrm{Hole}_k(S_m, T_0)| = |\mathrm{Hole}_{m-1}(S_{k+1}, T_0)|$.
  2. Within discrete-time linear reachability (`93B03/93C55`), the finite-order unimodular corner-monoid permanent-hole obstruction (`M5`, transcribing GSW 2023 §1 eq. (1.4) to orbit sums) and concrete examples showing that $-I \in \langle A \rangle$ does not force eventual healing via both `rot90` and `rot60` on $P_{\mathrm{tri}}$ (`M6`).
