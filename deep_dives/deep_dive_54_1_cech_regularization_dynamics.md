# Dynamical Phase Transitions, DAG Depth Stabilization Law, and Period-2 Uniqueness for Asymmetric Čech Pretopological Regularization Operators $R = i \circ c$

> [!WARNING]
> **v5.1 Independent Audit Status & Errata Notice (`2026-12-23`) — Case `54-1` (`54A05 → 37B15`)**
> - **Current Audit Tier / Status**: **Provisional Tier 2 (Remediation Pending)** *(All tiers are conditional on formal and documentation remediation; legacy `v4.0` review reports and self-ratings have been retired and removed from this repository.)*
> - **Audit Summary & Known Errata**: **v5.1 errata**: Downgraded from legacy `Tier 1`; formal correctness audit failed (5 self-audit inconsistencies including unqualified `"superpolynomial phase transition"` and unproved scope claims); missing prior-art citations to Robert (1980/1986) and modal logic `KTB`. **Prior art**: Kuratowski (1922), Hammer (1960), Matheron (1975), Robert (1980/1986), Serra (1982), Peleg (1984), Yao (1996/1998), Gardner–Jackson (2008). **Formalized scope**: Iterated asymmetric Čech regularization $R=i\circ c$ via `GaloisConnection`/`ClosureOperator`, period-2 obstruction, bounded-depth DAG stabilization, and `circulant4` uniqueness.

**MSC2020 Bridge**: `54A05` (Topological spaces and generalizations: Čech pretopological / preclosure spaces) $\to$ `37B15` (Dynamical aspects of cellular automata and discrete monotone dynamical systems; linked with `05C20` directed graphs)  
**Formalization Module**: `MathlibEven/V4/CechRegularizationDynamics.lean` (Lean 4 `v4.37.0-rc1` + Mathlib `v4.37.0-rc1`)  
**Axiom Audit Script**: `VerifyV4_54_1.lean` (30/30 audited declarations — all 10 main theorems and all 20 supporting lemmas — strictly within `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`, zero dead definitions)  
**Tier**: Provisional Tier 2 (Remediation Pending) (see v5.1 Audit Notice above)

---

## 1. Executive Summary & Accessible Problem Statement

In classical point-set topology, a Kuratowski closure operator $c$ satisfies $c(c(A)) = c(A)$ (idempotence), and the associated regularization operator $R = i \circ c$ (interior of closure) is itself idempotent ($R^2 = R$): applying $R$ once turns every set into a regular open set, and iterating $R$ further produces nothing new. Dropping idempotence yields a **Čech closure space** (or **pretopological space**, introduced by Čech in 1966 and developed systematically by Brissaud 1975 and Belmandt 1993, 2011).

Every reflexive binary relation $G : \alpha \to \alpha \to \mathrm{Prop}$ on an arbitrary (finite or infinite) set $\alpha$ induces a Čech closure operator $c_G(A) := \{y \mid \exists x \in A,\; G(x, y)\}$ (out-neighborhood) and its complement-dual interior $i_G(A) := \{v \mid \forall x,\; G(x, v) \to x \in A\} = (c_G(A^c))^c$. Equivalently, in generalized rough set theory (Pawlak 1982; Yao 1996, 1998), $c_G = \overline{G}$ and $i_G = \underline{G}$ are the upper and lower rough approximation operators induced by $G$, so the **regularization operator**
$$R_G := i_G \circ c_G = \underline{G} \circ \overline{G}$$
is the iterated lower-of-upper rough approximation, with complement-dual regular-closed operator $R_G^* := c_G \circ i_G = \overline{G} \circ \underline{G}$.

In two classical regimes, iterating $R_G$ is idempotent ($R_G^2 = R_G$, period identically $1$, transient $\le 1$) `[Lean-Verified]`:
1. **Transitive relations** (Kuratowski / Alexandrov topologies, closure idempotence index $\operatorname{idx}(c) \le 1$);
2. **Symmetric relations** (tolerance spaces / mathematical morphology closings, where $(c_G, i_G)$ forms a Galois connection and $R_G = i_G \circ c_G$ is natively a Mathlib `ClosureOperator (Set α)`).

Once transitivity and symmetry are **simultaneously** dropped, $(c_G, i_G)$ is no longer a Galois adjunction, and $R_G = i_G \circ c_G$ becomes a two-layer ($\forall\exists$) discrete monotone dynamical system. This work establishes a machine-verified formalization of its dynamics `[Lean-Verified]`:

1. **Exact Monotonicity, Complement Conjugacy, and Algebraic Collapse (`M1`–`M2`, L124, L161, L209, L241)** `[Lean-Verified]`: On arbitrary (possibly infinite) reflexive spaces, $(R_G^*)^{[t]}(A) = (R_G^{[t]}(A^c))^c$ for all $t \in \mathbb{N}$; expansiveness ($\forall A,\; A \subseteq R_G(A)$) holds iff $G$ is symmetric; contractiveness ($\forall A,\; R_G(A) \subseteq A$) and identity ($R_G = \mathrm{id}$) each hold iff $G$ is discrete; and transitivity or symmetry forces $R_G^2 = R_G$, with symmetric $R_G$ packaged directly as `symmetricCechClosureOperator : ClosureOperator (Set α)`.
2. **Monotone Periodic-Orbit Antichain & Universal Period-2 Two-Hole Obstruction (`M3`, L269)** `[Lean-Verified]`: Every periodic orbit of any monotone set operator is an antichain. On any reflexive space $(\alpha, G)$, any period-2 orbit $R_G(A) = B$, $R_G(B) = A$, $A \ne B$ forces $A \cup B \subseteq c_G(A) \cap c_G(B)$ with $c_G(A) \ne c_G(B)$ both proper subsets, leaving **at least two distinct vertices outside $A \cup B$**.
3. **Bounded-Depth DAG Stabilization Law & Directed-Path Tightness (`M4`, L480)** `[Lean-Verified]`: On any (possibly infinite) reflexive DAG admitting a strict-edge-increasing depth function $\mathrm{depth} : \alpha \to \mathbb{N}$, every vertex $v$ stabilizes permanently under $R_G$ by step $\mathrm{depth}(v)$ via a single-bit recurrence; hence bounded height $H$ forces global aperiodicity and $\operatorname{trans}(R_G) \le H$. Moreover, directed paths $P_n$ attain exact tightness $\operatorname{trans}(R_G) = n - 1$ for every $n \ge 1$.
4. **Hub-Cycle Exact LCM-Period Family at $\operatorname{idx}(c) = 1 \to 2$ (`M5`, L668) & Sharp $C_2$ Absorption Boundary (`M9`, L1559)** `[Lean-Verified]`: For every nonempty list $ks$ with $\forall k \in ks,\; k \ge 3$, the hub-cycle space $\mathrm{HubCycle}(ks) = (\bigsqcup C_{k_j}) + h$ has exact strongly connected diameter $2$, exact closure index $\operatorname{idx}(c) = 2$ ($c^3 = c^2 \ne c$), and an explicit periodic orbit of exact minimal period `listLcm ks` ($\operatorname{lcm}(ks)$) — instantiated at `[3, 4]` ($n = 8$, exact minimal period $12 > 8$) and `[3, 4, 5]` ($n = 13$, exact minimal period $60 > 13$). Lowering even one cycle to a symmetric 2-cycle $C_2$ triggers 1-step absorption of $\{0, 1\}$, collapsing the period of $\mathrm{HubCycle}(2 :: ks)$ to $\operatorname{lcm}(ks)$ ($C_2 \sqcup C_4 + h \mapsto 4$; $C_2 \sqcup C_3 + h \mapsto 3 < 6 = \operatorname{lcm}(2, 3)$).
5. **Exact Small-Universe Thresholds & Separation Boundaries (`M6`–`M8`, L933, L1072, L1442)** `[Lean-Verified]`:
   - For all $n \le 3$, period-2 orbits are **conceptually impossible** (zero brute force, directly from the two-hole obstruction), complemented by a complete kernel-verified 64-graph census on `Fin 3` (`8` symmetric, `29` transitive, `44` idempotent including `12` asymmetric non-transitive, exact `(max_per, max_trans)` counts `1 / 43 / 18 / 2`, zero period-2, sub-idempotent $\iff$ idempotent, explicit witness `mask = 21`).
   - At $n = 4$, **every** reflexive relation admitting a period-2 orbit is **algebraically isomorphic** (via an explicit Mathlib `Equiv` $\varphi : \mathrm{Fin}\, 4 \simeq \mathrm{Fin}\, 4$) to the 2-step circulant digraph `circulant4` ($u \to u, u+1, u+2 \pmod 4$, $\{0\} \leftrightarrow \{2\}$), with `Fintype.card (Equiv.Perm (Fin 4)) = 24` and `Fintype.card (Aut circulant4) = 4`.
   - Sharp separation witnesses: an $n = 5$ reflexive DAG with $\operatorname{idx}(c) = 2$ yet $\operatorname{trans}(R) = 3 > 2$, and an $n = 4$ reflexive digraph satisfying global sub-idempotence $R^2 \subseteq R$ yet failing idempotence ($\exists A, R^2(A) \ne R(A)$).

---

## 2. Foundations & Accessible Glossary (Set Theory + Lean/Mathlib Entry Points)

Every mathematical definition and Mathlib abstraction used in this formalization is defined explicitly below for readers familiar with elementary set theory and new to Lean 4 / Mathlib:

- **Sets & Set Algebra (`Set α`)**: In Mathlib (`Mathlib.Data.Set.Basic`), a subset `A : Set α` of a type `α : Type u` is represented directly by its membership predicate `α → Prop`, with standard notation `x ∈ A`, `A ⊆ B`, `∅`, `Set.univ` ($\top$), `Aᶜ` (complement), `A ∪ B`, and `A ∩ B`.
- **Binary Relations & Standard Properties**: A directed graph (possibly with self-loops, on a finite or infinite vertex set $\alpha$) is modeled as a binary relation `G : α → α → Prop`. We define the four classical structural properties explicitly:
  - **Reflexive (`IsRefl G`, L60)**: $\forall x,\; G(x, x)$ (every vertex has a self-loop).
  - **Symmetric (`IsSym G`, L64)**: $\forall x, y,\; G(x, y) \to G(y, x)$ (every directed edge has its reverse).
  - **Transitive (`IsTrans G`, L68)**: $\forall x, y, z,\; G(x, y) \to G(y, z) \to G(x, z)$.
  - **Discrete (`IsDiscrete G`, L72)**: $\forall x, y,\; G(x, y) \to x = y$ (only self-loops exist).
- **Čech Pretopological / Rough Approximation Operators**:
  - **Čech closure / upper rough approximation (`cechClos G`, L76)**: $c_G(A) = \{y \mid \exists x \in A,\; G(x, y)\}$ (Čech 1966; Yao 1998).
  - **Čech interior / lower rough approximation (`cechInt G`, L81)**: $i_G(A) = \{v \mid \forall x,\; G(x, v) \to x \in A\} = (c_G(A^c))^c$.
  - **Regularization (`cechReg G`, L85)** and **Dual Regularization (`cechRegDual G`, L89)**: $R_G(A) := i_G(c_G(A))$ and $R_G^*(A) := c_G(i_G(A))$.
- **Monotonicity & Operator Iteration (`Monotone`, `f^[t]`)**:
  - `Monotone F` (`Mathlib.Order.Monotone.Basic`, imported via `Mathlib.Order.Closure`) states $A \subseteq B \implies F(A) \subseteq F(B)$.
  - `F^[t] A` (`Function.iterate`, Mathlib entry point: `Mathlib.Logic.Function.Iterate`) denotes applying $F$ to $A$ exactly $t \in \mathbb{N}$ times ($F^{[0]}(A) = A$, $F^{[t+1]}(A) = F(F^{[t]}(A))$).
  - The **closure idempotence index** $\operatorname{idx}(c)$ is the least $k \ge 0$ with $c^{k+1} = c^k$; the **transient length** $\operatorname{trans}(R)$ of an aperiodic operator $R$ is the least $k \ge 0$ with $R^{k+1} = R^k$.
- **Galois Connection & Mathlib Closure Operator (`GaloisConnection`, `ClosureOperator (Set α)`)**:
  - A **Galois connection** `GaloisConnection l u` (`Mathlib.Order.GaloisConnection.Basic`, imported via `Mathlib.Order.Closure`) between two maps $l, u : \mathrm{Set}\,\alpha \to \mathrm{Set}\,\alpha$ satisfies $l(A) \subseteq B \iff A \subseteq u(B)$.
  - A **Mathlib closure operator** `ClosureOperator (Set α)` (`Mathlib.Order.Closure`) bundles a map `toFun : Set α → Set α` together with proofs of `monotone'`, `le_closure'` (extensiveness: $A \subseteq \mathrm{cl}(A)$), and `idempotent'` ($\mathrm{cl}(\mathrm{cl}(A)) = \mathrm{cl}(A)$).
- **Bijections, Permutations, and Finite Cardinality (`Equiv`, `Equiv.Perm`, `Fintype.card`)**:
  - `α ≃ β` (`Equiv`, core/Mathlib) is a bundled bijection with explicit two-sided inverse; `Equiv.Perm α := α ≃ α` is the symmetric group of permutations of $\alpha$, whose finite cardinality is given by `Fintype.card` (`Mathlib.Data.Fintype.Card`, `Mathlib.Data.Fintype.Perm`).
- **Directed Acyclic Graph (DAG) with Depth Map**: A reflexive relation $G$ admitting a height/depth function $\mathrm{depth} : \alpha \to \mathbb{N}$ strictly increasing along every non-loop edge ($G(u, v) \land u \ne v \implies \mathrm{depth}(u) < \mathrm{depth}(v)$). On a finite reflexive DAG, setting $\mathrm{depth}(v)$ to the maximum length of a strict directed path ending at $v$ gives a depth map bounded by $H$ (the longest strict directed path length in $G$).

---

## 3. Master 1-to-1 Checklist & Formalization Mapping Table (`M1`–`M10`)

Every mandatory requirement (`M1`–`M10`) maps 1-to-1 to an exact Lean declaration in `MathlibEven/V4/CechRegularizationDynamics.lean`, audited in `VerifyV4_54_1.lean`:

| ID | Requirement / Result | Exact Lean Declaration | Line | Axioms (Audited in `VerifyV4_54_1.lean`) | Report Section |
| :--- | :--- | :--- | :---: | :--- | :--- |
| **M1** | `Set α` setup, monotonicity of `c, i, R, R*`, `∅`/`Set.univ` preservation, all-iterate complement conjugacy | `cechClos`, `cechInt`, `cechReg`, `cechRegDual`, `cech_monotone_and_complement_duality` | L76, L81, L85, L89, L124 | `[propext, Classical.choice, Quot.sound]` | Section 4.1 |
| **M2** | Expansiveness $\iff$ symmetry, contractiveness/`R=id` $\iff$ discreteness, trans./sym. $\implies R^2=R$, Mathlib `ClosureOperator` | `expansion_contraction_exact_char`, `symmetricCechGaloisConnection`, `transitive_or_symmetric_implies_idempotent`, `symmetricCechClosureOperator` | L161, L196, L209, L241 | `[propext, Classical.choice, Quot.sound]` | Section 4.2 |
| **M3** | Monotone periodic-orbit antichain & period-2 two-hole obstruction on arbitrary reflexive spaces | `monotone_periodic_orbit_antichain` | L269 | `[propext, Classical.choice, Quot.sound]` | Section 4.3 |
| **M4** | Bounded-depth (possibly infinite) reflexive DAG stabilization ($\operatorname{trans}(R) \le H$) & exact `P_n` tightness ($n - 1$) | `pathGraph`, `dag_depth_stabilize`, `dag_depth_stabilization_and_path_tightness` | L371, L375, L480 | `[propext, Classical.choice, Quot.sound]` | Section 4.4 |
| **M5** | Hub-cycle exact `lcm`-period family at $\operatorname{idx}(c)=1\to 2$: diameter 2, $c^3=c^2\ne c$, minimal period `listLcm ks`, `[3,4]` (`8 → 12`) & `[3,4,5]` (`13 → 60`) | `HubVert`, `hubGraph`, `hubState`, `listLcm`, `hub_cycle_family_superpolynomial_phase_transition` | L647, L650, L656, L547, L668 | `[propext, Classical.choice, Quot.sound]` | Section 5.1 |
| **M6** | Conceptual $n \le 3$ period-2 impossibility + complete kernel-verified 64-graph `Fin 3` census + explicit `mask = 21` witness | `maskGraph3`, `allMasks64`, `n3_full_census_and_period2_impossibility` | L848, L922, L933 | `[propext, Classical.choice, Quot.sound]` | Section 6.1 |
| **M7** | $n = 4$ period-2 threshold (`circulant4`), conceptual algebraic uniqueness via `Equiv`, exact `|Aut| = 4` via `Equiv.Perm` | `circulant4`, `shift4`, `n4_period2_exact_threshold_and_uniqueness` | L1051, L1055, L1072 | `[propext, Classical.choice, Quot.sound]` | Section 6.2 |
| **M8** | $n = 5$ DAG with $\operatorname{idx}(c) = 2$ yet $\operatorname{trans}(R) = 3 > 2$, and $n = 4$ sub-idempotent ($R^2 \subseteq R$) non-idempotent separation | `dag5Graph`, `subIdem4Graph`, `n5_dag_transient_exceeds_closure_index_and_n4_subidempotent_separation` | L1368, L1380, L1442 | `[propext, Classical.choice, Quot.sound]` | Section 6.3 |
| **M9** | Sharp `C_2` absorption boundary for `HubCycle (2 :: ks)`: 1-step absorption & period collapse to $\operatorname{lcm}(ks)$ (`[2,4] ↦ 4`, `[2,3] ↦ 3 < 6`) | `hubC2AbsorbedState`, `hub_c2_absorption_failure_boundary` | L1541, L1559 | `[propext, Classical.choice, Quot.sound]` | Section 5.2 |
| **M10** | Clean `MathlibEven/V4/` build, 30/30 axioms clean, 0 dead defs, 0 hygiene leaks, 5 prior-art cuts, Originality Input Packet | `CechRegularizationDynamics.lean`, `VerifyV4_54_1.lean`, this document | All | 30/30 declarations clean; 0 errors/warnings/dead defs | Sections 2–8 |

---

## 4. Universal Structural Laws & DAG Depth Stabilization (`M1`–`M4`)

### 4.1 Monotonicity and All-Iterate Complement Conjugacy (`M1`)

**Theorem (`cech_monotone_and_complement_duality`, L124)** `[Lean-Verified]`: On any type $\alpha$ and any reflexive relation $G$:
1. $c_G$, $i_G$, $R_G = i_G \circ c_G$, and $R_G^* = c_G \circ i_G$ are all `Monotone` on `Set α`;
2. $A \subseteq c_G(A)$, $i_G(A) \subseteq A$, $R_G(\emptyset) = \emptyset$, and $R_G(\mathrm{Set.univ}) = \mathrm{Set.univ}$;
3. **Exact complement conjugacy at all time steps**: for every $t \in \mathbb{N}$ and every $A : \mathrm{Set}\,\alpha$,
   $$(R_G^*)^{[t]}(A) = \bigl(R_G^{[t]}(A^c)\bigr)^c.$$

**Consequence**: The dual regular-closed operator $R_G^* = c_G \circ i_G$ is conjugate to $R_G = i_G \circ c_G$ via the involutive bijection $A \mapsto A^c$, so $R_G^*$ and $R_G$ share identical period and transient spectra on every reflexive space.

### 4.2 Exact Expansion/Contraction Characterization & Mathlib `ClosureOperator` Collapse (`M2`)

**Theorem (`expansion_contraction_exact_char`, L161)** `[Lean-Verified]`: For every type $\alpha$ and reflexive $G$:
- $(\forall A,\; A \subseteq R_G(A)) \iff \mathrm{IsSym}(G)$ (converse witnessed by singletons $\{v\}$);
- $(\forall A,\; R_G(A) \subseteq A) \iff \mathrm{IsDiscrete}(G)$ (converse witnessed by co-singletons $\{w \mid w \ne y\}$: if $G(x, y)$ with $x \ne y$, then $c_G(\alpha \setminus \{y\}) = \alpha$, forcing $y \in R_G(\alpha \setminus \{y\}) \subseteq \alpha \setminus \{y\}$, contradiction);
- $(\forall A,\; R_G(A) = A) \iff \mathrm{IsDiscrete}(G)$.

**Theorem (`transitive_or_symmetric_implies_idempotent`, L209) & Mathlib Packaging (`symmetricCechGaloisConnection`, L196; `symmetricCechClosureOperator`, L241)** `[Lean-Verified]`:
1. If $G$ is **transitive**, then $c_G^2 = c_G$ and $R_G^2 = R_G$ (for $v \in R_G(A)$ and $G(x, v)$, transitivity puts every $w$ with $G(w, x)$ into $N^-(v) \subseteq c_G(A)$, so $x \in R_G(A) \subseteq c_G(R_G(A))$).
2. If $G$ is **symmetric**, then `(cechClos G, cechInt G)` is a native Mathlib `GaloisConnection` (`symmetricCechGaloisConnection`, L196), forcing $A \subseteq R_G(A)$ and $R_G^2 = R_G$, and directly defining the bundled Mathlib closure operator `symmetricCechClosureOperator G hrefl hsym : ClosureOperator (Set α)` (`symmetricCechClosureOperator_apply`, L248).

### 4.3 Monotone Periodic-Orbit Antichain & Period-2 Two-Hole Obstruction (`M3`)

**Theorem (`monotone_periodic_orbit_antichain`, L269)** `[Lean-Verified]`:
1. **Universal antichain law**: For *any* (even infinite!) type $\alpha$, any `Monotone` operator $F : \mathrm{Set}\,\alpha \to \mathrm{Set}\,\alpha$, and any periodic point $F^{[p]}(A) = A$ ($p > 0$), $F^{[s]}(A) \subseteq F^{[t]}(A) \implies F^{[s]}(A) = F^{[t]}(A)$. (Proof: write $F^{[t]}(A) = F^{[\Delta]}(X)$ where $X = F^{[s]}(A)$ and $\Delta = t + s p - s$; monotonicity gives $X \subseteq F^{[\Delta]}(X) \subseteq F^{[p \Delta]}(X) = X$ via `iterate_mul_period`, L254.)
2. **Universal period-2 two-hole obstruction**: On any reflexive $(\alpha, G)$, if $R_G(A) = B$, $R_G(B) = A$, and $A \ne B$, then $A$ and $B$ are incomparable, $A \cup B \subseteq c_G(A) \cap c_G(B)$, $c_G(A) \ne c_G(B)$, both $c_G(A)$ and $c_G(B)$ are proper subsets of $\alpha$, and hence there exist **two distinct vertices** $x \ne y$ outside $A \cup B$.

### 4.4 Bounded-Depth DAG Stabilization Law & Directed-Path Tightness (`M4`)

**Theorem (`dag_depth_stabilization_and_path_tightness`, L480)** `[Lean-Verified]`:
1. **Per-vertex stabilization (`dag_depth_stabilize`, L375)**: Let $G$ be any reflexive relation on any (possibly infinite) type $\alpha : \mathrm{Type}\, u$ equipped with $\mathrm{depth} : \alpha \to \mathbb{N}$ such that $G(u, v) \land u \ne v \implies \mathrm{depth}(u) < \mathrm{depth}(v)$. Then for every $A : \mathrm{Set}\,\alpha$, every $v : \alpha$, and every $t \ge \mathrm{depth}(v)$,
   $$v \in R_G^{[t]}(A) \iff v \in R_G^{[\mathrm{depth}(v)]}(A).$$
   In particular, if $\forall v,\; \mathrm{depth}(v) \le H$, then $R_G^{[H+1]}(A) = R_G^{[H]}(A)$ for every $A : \mathrm{Set}\,\alpha$ (global aperiodicity and $\operatorname{trans}(R_G) \le H$).
2. **Exact directed-path tightness**: For every $n \ge 1$, on the reflexive directed path `pathGraph n` (L371, $u \to u$ and $u \to u+1$), the singleton $\{0\}$ obeys $x \in R^{[t]}(\{0\}) \iff x \le t$ for all $t \in \mathbb{N}$. Thus $R^{[n]}(A) = R^{[n-1]}(A)$ for every $A$, while for every $n \ge 2$, $R^{[n-1]}(\{0\}) \ne R^{[n-2]}(\{0\})$, establishing exact tightness $\operatorname{trans}(R) = n - 1$.

**Proof Mechanism** `[Lean-Verified]`: Inducting on depth $d$: sources ($d = 0$) have $N^-(v) = \{v\}$, so $v \in R_G(B) \iff v \in B$, stabilizing at step $0$. At depth $d = m + 1$, every strict predecessor $u$ of $v$ (and every predecessor $w$ of $u$) has depth $\le m$, so by the induction hypothesis both predicates
$$P := (\forall u \ne v,\; G(u, v) \to u \in c_G(R_G^{[m]}(A))), \qquad Q := (\exists w \ne v,\; G(w, v) \land w \in R_G^{[m]}(A))$$
are independent of $k \ge m$. This yields the exact single-bit recurrence
$$v \in R_G^{[k+1]}(A) \iff P \land (Q \lor v \in R_G^{[k]}(A)) \qquad (\forall k \ge m).$$
Under all four truth-value combinations of $(P, Q)$, this 1-bit monotone step freezes permanently at $k = m + 1$.

---

## 5. The $\operatorname{idx}(c) = 1 \to 2$ Hub-Cycle Exact LCM-Period Family & $C_2$ Absorption Boundary (`M5`, `M9`)

### 5.1 Hub-Cycle Exact LCM-Period Family (`M5`)

For any list of cycle lengths `ks : List ℕ`, define `HubVert ks := Option (Σ i : Fin ks.length, Fin (ks.get i))` (L647) with universal bidirectional hub `none` and directed cycles $(i, x) \to (i, (x + 1) \bmod k_i)$ (`hubGraph ks`, L650).

**Theorem (`hub_cycle_family_superpolynomial_phase_transition`, L668)** `[Lean-Verified]`: For every nonempty `ks : List ℕ` with $\forall k \in ks,\; 3 \le k$:
1. `hubGraph ks` is reflexive and strongly connected of **exact diameter $2$** (every pair is connected in 2 steps via `none`, while $(i_0, 0) \not\to (i_0, 2)$ since $k_0 \ge 3$);
2. **Exact closure index $2$**: $c^3(A) = c^2(A)$ for all $A$ (since $c^2(A) = \top$ for nonempty $A$), while $c^2(\{(i_0, 0)\}) \ne c(\{(i_0, 0)\})$;
3. **Rigid shift & exact `lcm` period**: Starting from `A0 := hubState ks 0` (L656, one vertex $0$ on each cycle, hub excluded), $R^{[t]}(A_0) = \mathrm{hubState}\, ks\, t$ for all $t \in \mathbb{N}$. Hence $R^{[t]}(A_0) = A_0 \iff \mathrm{listLcm}\, ks \mid t$ (`listLcm_dvd_iff`, L550), giving **exact minimal period `listLcm ks`** ($\operatorname{lcm}(ks)$);
4. **Concrete super-vertex-count instantiations**:
   - `ks = [3, 4]`: `Fintype.card (HubVert [3, 4]) = 8` vertices, exact minimal period **`12 > 8`**;
   - `ks = [3, 4, 5]`: `Fintype.card (HubVert [3, 4, 5]) = 13` vertices, exact minimal period **`60 > 13`**.

Thus, crossing from $\operatorname{idx}(c) = 1$ (where every relation is transitive and $R^2 = R$ by `M2`) to $\operatorname{idx}(c) = 2$ yields exact minimal period `listLcm ks` for arbitrary lists `ks` of cycle lengths $\ge 3$ on strongly connected diameter-2 spaces (including `12 > 8` on `[3, 4]` and `60 > 13` on `[3, 4, 5]`).

### 5.2 Sharpness of $k_j \ge 3$: The $C_2$ Absorption Failure Boundary (`M9`)

**Theorem (`hub_c2_absorption_failure_boundary`, L1559)** `[Lean-Verified]`: For every nonempty `ks : List ℕ` with $\forall k \in ks,\; 3 \le k$, on `HubCycle (2 :: ks)`:
1. The space remains reflexive, strongly connected of diameter $2$, with $c^3 = c^2$;
2. Because $C_2$ is symmetric, $c(A_0)$ covers **both** vertices $\{0, 1\}$ of $C_2$ in step $1$, forcing $R^{[t+1]}(A_0) = \mathrm{hubC2AbsorbedState}\, ks\, (t + 1)$ (L1541) for every $t \in \mathbb{N}$: $C_2$ saturates permanently to $\{0, 1\}$ after 1 step and contributes factor **`1` (not `2`)** to the orbit period;
3. Consequently, $R^{[t+1]}(A_0) = R^{[1]}(A_0) \iff \mathrm{listLcm}\, ks \mid t$, collapsing the minimal period to $\operatorname{lcm}(ks)$:
   - $C_2 \sqcup C_4 + h$ (`Fintype.card = 7`): exact minimal period **`4`**;
   - $C_2 \sqcup C_3 + h$ (`Fintype.card = 6`): exact minimal period **`3 < 6 = Nat.lcm 2 3`**.

---

## 6. Small-Universe Thresholds, Conceptual Uniqueness, and Sharp Separation Boundaries (`M6`–`M8`)

### 6.1 Conceptual $n \le 3$ Period-2 Impossibility & Exact 64-Graph Census (`M6`)

**Theorem (`n3_full_census_and_period2_impossibility`, L933)** `[Lean-Verified]`:
1. **Conceptual proof for all $n \le 3$ (zero brute force)**: Any period-2 orbit $A \ne B$ yields incomparable $A, B$ (giving distinct $a \in A \setminus B$ and $b \in B \setminus A$) plus two distinct holes $x, y \notin A \cup B$ by `M3` — four pairwise distinct elements in `Fin n`, impossible for $n \le 3$.
2. **Complete kernel-verified 64-graph census on `Fin 3`** (strictly checked via `decide`, zero `native_decide`):
   - `8` symmetric, `29` transitive, **`44` idempotent** (of which **`12`** are neither symmetric nor transitive);
   - Exact `maxStats3` `(max_period, max_transient)` distribution across all `64` reflexive digraphs:
     - `(1, 0)`: `1`;
     - `(1, 1)`: `43`;
     - `(1, 2)`: `18`;
     - `(3, 1)`: `2`;
   - **`0`** graphs admit a period-2 orbit;
   - On all `64` graphs, sub-idempotence ($R^2 \subseteq R$) is equivalent to idempotence ($R^2 = R$).
3. **Explicit minimal witness (`mask = 21`, off-diagonal edges $\{(0, 1), (1, 0), (2, 0)\}$)**: Proven directly on `Set (Fin 3)` to be reflexive, neither symmetric nor transitive, yet globally idempotent ($R^2 = R$).

### 6.2 Exact $n = 4$ Period-2 Threshold, Conceptual `Equiv` Uniqueness & $|\mathrm{Aut}| = 4$ (`M7`)

**Theorem (`n4_period2_exact_threshold_and_uniqueness`, L1072)** `[Lean-Verified]`:
1. **Existence**: The 2-step circulant digraph `circulant4` (L1051, $u \to u, u+1, u+2 \pmod 4$) is reflexive, has exact closure index $2$ ($c^3 = c^2 \ne c$), and realizes the period-2 orbit $\{0\} \leftrightarrow \{2\}$ under $R$.
2. **Conceptual algebraic uniqueness (no 4,096-graph brute force)**: For *every* reflexive relation $G$ on `Fin 4` admitting any period-2 orbit $A \ne B$, there exists an explicit Mathlib bijection $\varphi : \mathrm{Fin}\, 4 \simeq \mathrm{Fin}\, 4$ such that $\forall u, v,\; G(\varphi(u), \varphi(v)) \iff \mathrm{circulant4}(u, v)$.
   - *Mechanism*: The two-hole obstruction (`M3`) forces $A = \{a\}$, $B = \{b\}$, and distinct $c, d \notin \{a, b\}$ with $c_G(A) = \{a, b, c\}$ and $c_G(B) = \{a, b, d\}$. Then $i_G(c_G(A)) = \{b\}$ forces $G(d, v) \iff v \ne b$, while $i_G(c_G(B)) = \{a\}$ forces $G(c, v) \iff v \ne a$, uniquely determining all 16 truth values of $G$ via $(0, 1, 2, 3) \mapsto (a, c, b, d)$!
3. **Exact automorphism count via Mathlib `Equiv.Perm` & `Fintype.card`**: Since $\neg\,\mathrm{circulant4}(u, v) \iff v \equiv u + 3 \pmod 4$, every automorphism $\varphi \in \mathrm{Equiv.Perm}(\mathrm{Fin}\, 4)$ satisfies $\varphi(u + 3) \equiv \varphi(u) + 3 \pmod 4$ and is uniquely determined by $\varphi(0)$ as `shift4 (φ 0)` (L1055). Hence `Fintype.card (Equiv.Perm (Fin 4)) = 24` and `Fintype.card { φ : Equiv.Perm (Fin 4) // ∀ u v, circulant4 (φ u) (φ v) ↔ circulant4 u v } = 4`.

### 6.3 Sharp Separation Boundaries at $n = 5$ and $n = 4$ (`M8`)

**Theorem (`n5_dag_transient_exceeds_closure_index_and_n4_subidempotent_separation`, L1442)** `[Lean-Verified]`:
1. **Closure-index upper-bound failure (`dag5Graph`, L1368)**: On `Fin 5` with off-diagonal edges $\{(0,1), (0,3), (1,2), (1,3), (2,3), (3,4)\}$, $G_5$ is a reflexive DAG ($u \to v, u \ne v \implies u < v$) with exact closure index $\operatorname{idx}(c) = 2$ ($c^3 = c^2 \ne c$), yet on $\{0\}$ we have $R^{[3]}(\{0\}) \ne R^{[2]}(\{0\})$ and $R^{[4]} = R^{[3]}$ globally, proving $\operatorname{trans}(R) = 3 > 2 = \operatorname{idx}(c)$. Thus DAG transient length is governed by **longest directed path length** (`M4`), *not* by closure index $\operatorname{idx}(c)$!
2. **Sub-idempotence vs. idempotence separation (`subIdem4Graph`, L1380)**: On `Fin 4` with off-diagonal edges $\{(0,3), (1,3), (2,0)\}$, $R$ satisfies global sub-idempotence $\forall A : \mathrm{Set}(\mathrm{Fin}\, 4),\; R(R(A)) \subseteq R(A)$, yet fails idempotence ($\exists A : \mathrm{Set}(\mathrm{Fin}\, 4),\; R(R(A)) \ne R(A)$). Combined with `M6`, $n = 4$ is the **exact threshold** separating sub-idempotence from idempotence.

---

## 7. Prior-Art Comparison & Six-Stream Literature Cut

We explicitly delineate our formalization against all six related mathematical literatures:

1. **Čech Closure & Pretopological Spaces** — Eduard Čech (1966, *Topological Spaces*, revised by Z. Frolík & M. Katětov), Marcel Brissaud (1975, *"Les espaces prétopologiques"*), Z. T. Belmandt (1993, *Manuel de prétopologie*; 2011, *Basics of Pretopology*, Editions Hermann), Bärbel M. R. Stadler & Peter F. Stadler (2002, *Basic Properties of Closure Spaces*), and Monique Dalud-Vincent, Marcel Brissaud & Michel Lamure (pretopological graph & network modeling).
   - *Delta*: These foundational works develop axiomatics, connectedness, elementary closed sets, and clustering in pretopological spaces, rather than the discrete dynamical system generated by iterating the asymmetric regularization operator $R = i \circ c$, its DAG depth stabilization law, period-2 two-hole uniqueness, or hub-cycle exact LCM-period family.
2. **Generalized Rough Set Theory** — Zdzisław Pawlak (1982, *"Rough Sets"*, *Int. J. Comput. Inform. Sci.* 11: 341–356) and Y. Y. Yao (1996, *"Two views of the theory of rough sets in finite universes"*, *Int. J. Approx. Reason.* 15(4): 291–317; 1998, *"Constructive and algebraic methods of the theory of rough sets"*, *Inform. Sci.* 109(1–4): 21–47; 1998, *"Relational interpretations of neighborhood operators and rough set approximation operators"*, *Inform. Sci.* 111(1–4): 239–259).
   - *Exact Connection & Delta*: On a reflexive relation $G$, our $c_G(A) = \overline{G}(A)$ and $i_G(A) = \underline{G}(A)$ coincide exactly with Yao's generalized upper and lower rough approximation operators, making $R_G = i_G \circ c_G = \underline{G} \circ \overline{G}$ the iterated lower-of-upper rough approximation. While Pawlak and Yao classify algebraic identities and idempotence conditions under equivalence, preorder (transitive), and tolerance (symmetric) relations, this module formalizes the **asymmetric, non-transitive dynamical regime** (`M3`–`M9`).
3. **Kuratowski Closure-Complement Monoids** — Kazimierz Kuratowski (1922), P. C. Hammer (1960, *"Kuratowski's Closure Theorem"*, *Nieuw Arch. Wisk.*), D. Peleg (1984, *"A Generalized Closure and Complement Phenomenon"*, *Discrete Math.* 50: 285–293), B. J. Gardner & M. Jackson (2008, *"The Kuratowski Closure-Complement Theorem"*, *New Zealand J. Math.* 38: 9–44), and **M. Bowron** (`arXiv:2210.10928`; `arXiv:2504.14475`).
   - *Delta*: Kuratowski-type literature (including Bowron's recent work on closure-complement monoids) studies the total size and finiteness of the *entire* monoid generated by $\{c, (\cdot)^c\}$; this module isolates the iterated dynamics of the single regularization operator $R = i \circ c$ and formalizes exact complement conjugacy $(R^*)^{[t]}(A) = (R^{[t]}(A^c))^c$, DAG transient bounds, and the hub-cycle `listLcm ks` period family at $\operatorname{idx}(c) = 2$.
4. **Mathematical Morphology** — Georges Matheron (1975, *Random Sets and Integral Geometry*, Wiley) and Jean Serra (1982, *Image Analysis and Mathematical Morphology*, Academic Press).
   - *Delta*: Morphological closing $\phi = \varepsilon \circ \delta$ relies on a symmetric dilation–erosion adjunction (`GaloisConnection`), guaranteeing $A \subseteq \phi(A)$ and $\phi^2 = \phi$. We prove (`M2`) that expansiveness holds *if and only if* $G$ is symmetric, and analyze the non-adjunction asymmetric regime where closing loses both extensiveness and idempotence.
5. **Discrete Iterations & Monotone Boolean Networks** — **F. Robert (1980, 1986)**, *Discrete Iterations: A Metric Study* (Springer Series in Computational Mathematics, Vol. 6 — classical DAG/acyclic-interaction-graph global stabilization theorem, direct prior art for `M4` which we explicitly credit here); **E. Goles** & **A. Richard** (discrete monotone/Boolean network dynamics and periodic-orbit antichains); **X. Chen, Z. Gao & T. Başar** (`arXiv:1708.01975`).
   - *Delta*: Robert's (1980, 1986) theorem establishes finite-step convergence on acyclic interaction graphs; our `M4` proves a per-vertex single-bit depth stabilization law for $R_G = i_G \circ c_G$ on arbitrary (possibly infinite) bounded-depth reflexive DAGs with exact directed-path tightness $\operatorname{trans}(R) = n - 1$, while `M3`/`M6`/`M7` leverage the $\forall\exists$ structure of $R_G$ to prove the period-2 two-hole obstruction, $n \le 3$ impossibility, and `circulant4` uniqueness at $n = 4$.
6. **Modal Logic (`KT` / `KTB` / `S4` Frame Correspondence)** — G. E. Hughes & M. J. Cresswell, *A New Introduction to Modal Logic*; P. Blackburn, M. de Rijke & Y. Venema (2001), *Modal Logic* (Cambridge Univ. Press); and **L. Pacheco** (`arXiv:2609.00736`).
   - *Exact Connection & Cut*: On a reflexive Kripke frame $(\alpha, G)$ (logic `KT`), $c_G = \Diamond$ and $i_G = \Box$, so $R_G = \Box\Diamond$. Consequently, `M2(1)` (`∀ A, A ⊆ R_G A ↔ IsSym G`) is the standard semantic correspondence for **Brouwer's Axiom B** ($p \to \Box\Diamond p \iff$ symmetry, characterizing `KTB`), and transitivity (`S4`) yields $\Box\Diamond\Box\Diamond = \Box\Diamond$. We explicitly credit modal-logic frame correspondence for `M2(1)` and separate it from the non-symmetric, non-transitive iterative dynamics `M3`–`M9`.

---

## 8. Originality Input Packet & Reproducible Verification Record

### 8.1 Originality Input Packet
- **Domain Bridge**: `54A05` (Asymmetric Čech pretopological spaces / generalized rough approximations) $\to$ `37B15` (Discrete monotone dynamical systems on `Set α`) & `05C20` (Directed graphs).
- **Tier**: Provisional Tier 2 (Remediation Pending) (originality assessed independently; see v5.1 Audit Notice above).
- **Primary Formalized Results**:
  1. Algebraic characterization of expansiveness (explicitly credited to Brouwer Axiom B / `KTB` frame correspondence), contractiveness, identity, and Mathlib `ClosureOperator` / `GaloisConnection` collapse for $R_G = i_G \circ c_G$ on arbitrary reflexive spaces (`M1`, `M2`).
  2. Bounded-depth (possibly infinite) reflexive DAG stabilization theorem ($\operatorname{trans}(R_G) \le H$; explicitly cut against Robert 1980, 1986) via single-bit depth induction and exact directed-path tightness $\operatorname{trans}(R) = n - 1$ (`M4`), plus the $n = 5$ witness separating $\operatorname{trans}(R) = 3 > 2 = \operatorname{idx}(c)$ (`M8`).
  3. Universal period-2 two-hole obstruction (`M3`), conceptual period-2 impossibility for $n \le 3$ with full 64-graph kernel census (`M6`), and brute-force-free conceptual algebraic uniqueness of `circulant4` at $n = 4$ with exact `Fintype.card (Equiv.Perm (Fin 4)) = 24` and `Fintype.card (Aut circulant4) = 4` (`M7`).
  4. Infinite-family hub-cycle exact `listLcm ks` period family at $\operatorname{idx}(c) = 1 \to 2$ (`M5`, instantiated at `[3, 4] → 12` and `[3, 4, 5] → 60`) and $C_2$ 1-step absorption collapse boundary (`M9`).

### 8.2 Reproducible Machine-Verification Summary
- **Build Command**: `lake build MathlibEven` — **exit 0**, **0 errors, 0 warnings**.
- **Axiom Audit Command**: `lake env lean VerifyV4_54_1.lean` — **exit 0**, **30/30** audited declarations (all 10 main theorems + all 20 supporting lemmas) depend strictly on `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`, zero custom axioms).
- **Static Hygiene**: `1,767` lines, `65` top-level declarations (`30` theorems/lemmas), `0 sorry`, `0 admit`, `0 native_decide`, `0` custom `axiom`, `0 unsafe`, `0 partial def`, **0 dead definitions**, `0` local absolute path leaks, `0` CJK characters, `0` internal working-file references.
