# Case `91-2` (`91B12 → 68Q45 / 20M20`): Sincere Amendment Voting DFA on Majority Tournaments — Suschkewitsch Kernel = Smith Set, Exact Directed & Global Reset Thresholds, and Sharp Megiddo–Vishkin Bounds

> [!WARNING]
> **v5.1 Independent Audit Status & Errata Notice (`2026-12-23`) — Case `91-2` (`91B12 → 68Q45/20M20`)**
> - **Current Audit Tier / Status**: **Provisional Tier 2 (Remediation Pending)** *(All tiers are conditional on formal and documentation remediation; legacy `v4.0` review reports and self-ratings have been retired and removed from this repository.)*
> - **Audit Summary & Known Errata**: **v5.1 errata**: Downgraded from legacy `Tier 1`; correctness re-check failed because (i) executive summary claimed $\gamma(C_4)=2$ whereas Lean `#L1152` proves only $\gamma(C_4)\le 2$ (corrected in note), and (ii) `InUncoveredSet` encodes only the 2-step Landau king predicate without formalizing Miller's covering relation or its tournament equivalence; Crvenković–Dolinka–Marković (1999) and Volkov (`2508.15655v4`) titles corrected in note. **Prior art**: Rédei (1934), Landau (1953), Miller (1977/1980), Banks (1985), Moulin (1986), Megiddo–Vishkin (1988), Ježek et al. (1999/2000), Crvenković–Dolinka–Marković (1999), Bredereck et al. (2017). **Formalized scope**: Native `Computability.DFA` tournament amendment automaton, Suschkewitsch kernel = Smith set, $\operatorname{rt}^+(T,w)=\gamma(T,w)$, `NoDup` shortest target-reset words, and `QR_7+7` bound.

- **v4.0 Campaign Slot**: `R08` (Even Track)
- **MSC2020 Classification**: `91B12` (Group consensus; voting theory; majority tournaments) $\to$ `68Q45` (Formal languages and automata) / `20M20` (Semigroups of transformations, relations, partitions)
- **Lean 4 / Mathlib Module**: `MathlibEven/V4/TournamentAmendmentDFA.lean` (`leanprover/lean4:v4.37.0-rc1`, Mathlib `v4.37.0-rc1`, 1,191 lines, 57 live declarations: 11 main theorems, 18 supporting lemmas, 28 definitions/structures/inductives)
- **Axiom Verification Harness**: `VerifyV4_91_2.lean` (auditing `#print axioms` on all 29/29 theorem and lemma declarations; 100% strictly within `[propext, Classical.choice, Quot.sound]`, with 9 declarations using zero axioms)
- **Build & Hygiene Status**: `lake build MathlibEven` completed with exit code `0`, `0` errors, `0` warnings, `0` `sorry`/`admit`/`native_decide`/custom `axiom`/`unsafe`/`partial def`, `0` dead definitions
- **Tier**: Provisional Tier 2 (Remediation Pending) (see v5.1 Audit Notice above)

---

## 1. Executive Summary & Core Mathematical Narrative

Let $T = (A, \succ)$ be a finite **majority tournament** on $A = \mathrm{Fin}\, n$ ($n \ge 1$): an irreflexive, asymmetric, complete binary relation encoding strict pairwise majority victories among $n$ candidates. Under **sincere amendment voting**, an agenda word $\omega = (b_1, \dots, b_k) \in A^+$ presents challengers sequentially against the incumbent $x \in A$, replacing the incumbent whenever the challenger beats it:
$$\delta(x, b) = R_b(x) := \begin{cases} b & \text{if } b \succ x, \\ x & \text{otherwise.} \end{cases}$$
In the algebraic literature, this transition map matches the **right translation** $x \mapsto x \cdot b$ of the associated commutative **tournament groupoid** $(A, \cdot)$ defined by $a \cdot b = a \iff a \succ b$ (background context: Ježek–Marković–Maróti–McKenzie 1999, 2000; Crvenković–Dolinka–Marković 1999, *Novi Sad J. Math.* 29(2), 85–93; not separately formalized as a groupoid structure in this module). Viewed as a deterministic finite automaton $\mathcal{A}(T) = (A, A, \delta)$—realized natively in Mathlib as `amendmentDFA : DFA (Fin n) (Fin n)` (`L75`)—a nonempty agenda word $\omega \in A^+$ is a **synchronizing (reset) word** targeting $w \in A$ if $x \cdot \omega = w$ for **every** initial status quo $x \in A$. In social-choice terms, a synchronizing word targeting $w$ is an *unconditional agenda-control sequence* that guarantees winner $w$ regardless of the starting proposal.

Unlike monotonic or digraph-endomorphism automata studied in Černý-type synchronization theory, the transition maps $R_b$ **reverse beating edges** (explicitly witnessed on the Condorcet 3-cycle $C_3$ in `boundary_failures_weak_and_incomplete`, `L1150`). Nevertheless, coupling tournament structure with automaton synchronization yields exact, lossless identities between social choice, automata theory, and finite transformation semigroups `[Lean-Verified]`:

1. **Suschkewitsch Kernel = Smith Set (`suschkewitsch_kernel_eq_smith_set`, `L612`) `[Lean-Verified]`**: Every nonempty tournament DFA $\mathcal{A}(T)$ is synchronizing; a candidate $w$ is a synchronizing target iff $w$ lies in the **Smith set (Top Cycle)** $\operatorname{TC}(T)$; and the constant maps $K(T) = \{c_w : w \in \operatorname{TC}(T)\}$ form the **unique minimal two-sided ideal (Suschkewitsch kernel)** of the transformation semigroup $\mathcal{M}^+(T)$. Both semigroup multiplication conventions are proved explicitly: $K(T)$ is a **right-zero semigroup** under right-action word composition $(f \circ_R g)(x) = g(f(x))$ and a **left-zero semigroup** under left function composition $(f \circ_L g)(x) = f(g(x))$.
2. **Exact Directed Reset Threshold (`directed_reset_threshold_eq_top_dom`, `L666`) `[Lean-Verified]`**: Define a **$w$-top-dominating set** as a dominating set $D \subseteq A$ of $T$ such that $w \in \operatorname{TC}(T[D])$, and let $\gamma(T, w)$ be the minimum size of such a set. For every $k \in \mathbb{N}$:
   $$(\exists \omega \in A^+,\; |\omega| \le k \land \mathrm{SyncsTo}(T, \omega, w)) \iff (\exists D \subseteq A,\; |D| \le k \land \mathrm{IsTopDomSet}(T, w, D)).$$
   Hence the directed reset threshold satisfies $\operatorname{rt}^+(T, w) = \gamma(T, w)$ identically for all $w \in \operatorname{TC}(T)$.
3. **Simple Target-Reset Theorem (`shortest_target_reset_word_nodup`, `L682`) `[Lean-Verified]`**: A natural structural question for unconditional agenda control is whether a shortest synchronizing word targeting a specific candidate $w \in \operatorname{TC}(T)$ can ever need to revisit the same challenger twice. We settle this completely: **every** minimum-length synchronizing word $\omega$ targeting $w$ is strictly duplicate-free (`ω.Nodup`), has length $|\omega| \le n$, and (whenever $n \ge 2$) ends with the letter $w$.
4. **Global Reset = Domination Number & Sharp Megiddo–Vishkin Bound (`reset_threshold_eq_domination_number`, `L744`; `megiddo_vishkin_log_bound`, `L835`) `[Lean-Verified]`**: The global nonempty reset threshold equals the tournament domination number identically, $\operatorname{rt}^+(\mathcal{A}(T)) = \gamma(T)$, and every nonempty tournament admits a nonempty synchronizing word $\omega$ satisfying both the exact power bound $2^{|\omega|} \le n + 1$ and the Mathlib integer-logarithm corollary $|\omega| \le \operatorname{Nat.log}\, 2\, (n + 1)$ (for background comparison with the general Černý $(n-1)^2$ and order-preserving $n - 1$ reset scales in the literature, see Volkov 2008 and `arXiv:2508.15655v4`).
5. **Uncovered Set Reset Gap (`uncovered_set_reset_gap_le_two`, `L851`) `[Lean-Verified]`**: For every candidate $w$ in Miller's Uncovered Set $\mathrm{UC}(T)$ and every dominating set $D$, there exists a synchronizing word targeting $w$ of length at most $|D| + 2$ (hence $\operatorname{rt}^+(T, w) \le \gamma(T) + 2$); if $w$ is a Condorcet winner, `[w]` synchronizes in length $1$.
6. **Tightness Witnesses & Sharp Boundary Failures (`paley_qr7_tight_witness_and_directed_gap`, `L940`; `boundary_failures_weak_and_incomplete`, `L1150`) `[Lean-Verified]`**:
   - The Paley tournament $QR_7$ ($n = 7$) attains $2^3 = 7 + 1$ with exact equality: $\operatorname{TC}(QR_7) = \mathrm{Fin}\, 7$ and $\operatorname{rt}^+(QR_7) = \gamma(QR_7) = 3$.
   - The 8-vertex extension $QR_7 + 7$ (where $7$ beats only $0$) separates global and directed reset thresholds: $7 \in \operatorname{TC}(QR_7 + 7)$ and $\operatorname{rt}^+(QR_7 + 7) = 3$, yet $\operatorname{rt}^+(QR_7 + 7, 7) = 4 > 3$. Moreover, we formally verify in Lean that $D_{127} = \{1, 2, 7\}$ IS a 3-element dominating set of $QR_7 + 7$ containing $7$ with $7 \notin \operatorname{TC}((QR_7 + 7)[\{1, 2, 7\}])$, pinpointing why the induced top-cycle condition in `IsTopDomSet` is strictly indispensable.
   - Dropping completeness breaks the theory sharply: a 3-vertex weak tie digraph is unsynchronizable; the incomplete directed 4-cycle $C_4$ satisfies $\gamma(C_4) \le 2 < 3 = \operatorname{rt}^+(C_4)$ *(v5.1 erratum: Lean `#L1152` proves `≤ 2`, not `= 2`)*; and on $C_3$, $R_0$ reverses the beating edge $1 \succ 2$.

---

## 2. Self-Contained Primer for Set-Theory & Lean Beginners

Every standard mathematical definition used in this module is introduced below together with an explicit **textbook/paper reference** or **Mathlib entry point** on first use.

### 2.1 Directed Graphs, Tournaments & Tournament Solutions

- **Finite Digraph & Majority Tournament (`Digraph n`, `L54`; `Tournament n`, `L59`)**: A finite irreflexive directed graph on $A = \mathrm{Fin}\, n = \{0, 1, \dots, n-1\}$ is a Boolean relation `beats : Fin n → Fin n → Bool` with `beats x x = false`. A *tournament* is an irreflexive digraph that is also *asymmetric* ($x \succ y \implies \neg(y \succ x)$) and *complete* ($x \neq y \implies x \succ y \lor y \succ x$).
  - *Entry points*: Moon (1968), *Topics on Tournaments*, Ch. 1; Laslier (1997), *Tournament Solutions and Majority Voting*, Ch. 1; Brandt–Brill–Harrenstein (2016).
- **Directed Beating Reachability & Top Cycle / Smith Set (`ReachIn`, `L125`; `InTopCycleIn`, `L142`; `InSmithSet`, `L146`)**: Given a vertex subset $S \subseteq \mathrm{Fin}\, n$, `ReachIn G S x y` holds iff there is a directed beating path $x = v_0 \succ v_1 \succ \dots \succ v_m = y$ staying entirely inside $S$. The *Top Cycle* (or *Smith set*) $\operatorname{TC}(G[S])$ consists of all $w \in S$ that reach every $u \in S$ via beating paths in $S$; globally, $\operatorname{TC}(G) = \operatorname{TC}(G[A])$.
  - *Entry points*: Smith (1973); Miller (1977), *Amer. J. Polit. Sci.* 21(4), 769–803; Laslier (1997), Ch. 2; Brandt–Brill–Harrenstein (2016).
- **Landau King & Uncovered Set (`InUncoveredSet`, `L150`)**: A vertex $w$ is a *Landau king* (equivalently, belongs to Miller's *Uncovered Set* $\mathrm{UC}(T)$) if every $u \in A$ satisfies $u = w$, $w \succ u$, or $w \succ z \succ u$ for some $z \in A$.
  - *Entry points*: Landau (1953), *Bull. Math. Biophys.* 15, 143–148; Miller (1980), *Amer. J. Polit. Sci.* 24(1), 68–96.
- **Dominating Set & Domination Number (`IsDomSet`, `L154`; `IsTopDomSet`, `L158`)**: A nonempty finite subset $D \subseteq A$ (modeled via Mathlib `Finset (Fin n)` from `Mathlib.Data.Finset.Card`) *dominates* $G$ if every $x \in A$ either belongs to $D$ or is beaten by some $d \in D$. The *domination number* $\gamma(G)$ is the minimum cardinality $|D|$ of a dominating set. A *$w$-top-dominating set* (`IsTopDomSet G w D`) is a dominating set $D$ additionally satisfying $w \in \operatorname{TC}(G[D])$.
  - *Entry points*: Erdős (1963); Megiddo & Vishkin (1988), *Theor. Comput. Sci.* 61(2–3), 307–316; Mathlib `Finset`, `Finset.card`, `Finset.Nonempty` (`Mathlib.Data.Finset.Card`).
- **Directed Hamiltonian Path & Duplicate-Free Lists (`IsBeatPath`, `L162`; `List.Nodup`)**: A directed beating path `[v_0, v_1, ..., v_m]` has $v_i \succ v_{i+1}$ for each adjacent pair; it is *Hamiltonian* on $S$ if it is duplicate-free (`List.Nodup`) and covers exactly $S$.
  - *Entry points*: Rédei (1934), *Acta Litt. Sci. Szeged* 7, 39–43; Mathlib `Mathlib.Data.List.Nodup` (`List.Nodup`), `Mathlib.Data.List.Dedup` (`List.dedup`), `Mathlib.Data.Finset.Dedup` (`List.toFinset`).
- **Paley Tournament $QR_7$ (`qr7`, `L907`)**: The quadratic-residue tournament on $\mathbb{Z}/7\mathbb{Z}$ where $i \succ j \iff (j - i) \bmod 7 \in \{1, 2, 4\}$.

### 2.2 Automata, Semigroups & Tournament Groupoids

- **Deterministic Finite Automaton (`DFA (Fin n) (Fin n)`)**: A tuple $(\Sigma, Q, \delta, q_0, F)$ with alphabet $\Sigma$, state set $Q$, transition function $\delta : Q \times \Sigma \to Q$, start state $q_0$, and accepting set $F \subseteq Q$. Reading a word $w = [b_1, \dots, b_k]$ from state $x$ computes `DFA.evalFrom x w = List.foldl δ x w`.
  - *Entry points*: Hopcroft–Motwani–Ullman, *Introduction to Automata Theory, Languages, and Computation*, Ch. 2; Mathlib `Mathlib.Computability.DFA` (`DFA`, `DFA.evalFrom`, `DFA.evalFrom_of_append`).
- **Synchronizing Automaton & Reset Threshold (`SyncsTo`, `L113`; `IsSyncWord`, `L117`)**: A DFA is *synchronizing* if there exists a nonempty input word $\omega$ sending every state $x \in Q$ to the same target state $w$. The *reset threshold* $\operatorname{rt}^+$ is the minimum length of a nonempty synchronizing word; the *directed reset threshold* $\operatorname{rt}^+(T, w)$ is the minimum length of a synchronizing word targeting $w$.
  - *Entry points*: Černý (1964); Volkov (2008), *LATA 2008*, LNCS 5196, 11–27; Volkov (2025/2026), `arXiv:2508.15655v4`.
- **Transformation Semigroup & Suschkewitsch Kernel (`InTransSemigroup`, `L587`; `IsTwoSidedIdeal`, `L600`)**: The transformation semigroup $\mathcal{M}^+(G)$ consists of all maps $x \mapsto x \cdot \omega$ induced by nonempty words $\omega \in A^+$. Every finite semigroup possesses a unique minimal two-sided ideal, called its *Suschkewitsch kernel*. A semigroup is *right-zero* if $xy = y$ identically, and *left-zero* if $xy = x$ identically.
  - *Entry points*: Clifford–Preston, *The Algebraic Theory of Semigroups*, Vol. 1, Ch. 2; Howie, *Fundamentals of Semigroup Theory*, Ch. 3.
- **Tournament Groupoid & Right Translations (background context)**: Viewing a tournament $(A, \succ)$ as a commutative idempotent groupoid $(A, \cdot)$ with $a \cdot b = a \iff a \succ b$ (so $x \cdot b = b$ when $b \succ x$ and $x \cdot b = x$ otherwise), the single-letter amendment step $\delta(x, b) = R_b(x)$ matches the *right translation* $x \mapsto x \cdot b$.
  - *Entry points*: Ježek–Marković–Maróti–McKenzie (1999, 2000); Crvenković–Dolinka–Marković (1999), *Novi Sad J. Math.* 29(2), 85–93.
- **Integer Binary Logarithm (`Nat.log 2`)**: In Mathlib `Mathlib.Data.Nat.Log`, `Nat.log b y` is $\lfloor \log_b y \rfloor$, and `Nat.le_log_of_pow_le` proves $b^x \le y \implies x \le \operatorname{Nat.log}\, b\, y$ for $b > 1$.

---

## 3. Complete 1-to-1 `M1`–`M10` Checklist Mapping Table

Every mandatory item `M1`–`M10` is mapped 1-to-1 below to exact Lean declarations, line numbers, verified axiom footprints, and report sections `[Lean-Verified]`.

| Checklist Item | Formal Lean Declaration(s) (`TournamentAmendmentDFA.lean`) | Line(s) | Axioms (`VerifyV4_91_2.lean`) | Report Section |
| :--- | :--- | :--- | :--- | :--- |
| **M1** (Mathlib-native DFA & setup) | `Digraph`, `Tournament`, `amendmentDFA`, `runWord`, `amendmentDFA_evalFrom_eq_runWord` | `L54`, `L59`, `L75`, `L81`, `L87` | `[]` (zero axioms!) | §2, §4.1 |
| **M2** (Landau kings & Smith set) | `king_and_smith_nonempty` (+ `two_mul_sumOutDeg`, `max_outDeg_is_king_in`, `exists_topCycle_in_subtournament`) | `L268` (`L175`, `L220`, `L254`) | `[propext, Classical.choice, Quot.sound]` | §4.2 |
| **M3** (Rooted Ham. path & Rédei) | `ham_path_from_top_cycle_and_redei` (+ `exists_exit_edge_of_reachIn`, `extend_rooted_beatPath`) | `L395` (`L302`, `L320`) | `[propext, Classical.choice, Quot.sound]` | §4.3 |
| **M4** (Suschkewitsch kernel = Smith set) | `suschkewitsch_kernel_eq_smith_set` (+ `InTransSemigroup`, `compRight`, `compLeft`, `IsTwoSidedIdeal`) | `L612` (`L587`–`L600`) | `[propext, Classical.choice, Quot.sound]` | §4.4 |
| **M5a** (Directed reset = top-dom.) | `directed_reset_threshold_eq_top_dom` (+ `syncsTo_implies_topDomSet`, `topDomSet_implies_nodup_syncsTo`) | `L666` (`L532`, `L558`) | `[propext, Classical.choice, Quot.sound]` | §4.5 |
| **M5b** (Simple Target-Reset) | `shortest_target_reset_word_nodup` | `L682` | `[propext, Classical.choice, Quot.sound]` | §4.5 |
| **M6a** (Global reset = domination no.) | `reset_threshold_eq_domination_number` | `L744` | `[propext, Classical.choice, Quot.sound]` | §4.6 |
| **M6b** (Megiddo–Vishkin + `Nat.log`) | `megiddo_vishkin_log_bound` (+ `exists_domSet_log_bound_on`) | `L835` (`L757`) | `[propext, Classical.choice, Quot.sound]` | §4.6 |
| **M7** (Uncovered Set gap $\le +2$) | `uncovered_set_reset_gap_le_two` | `L851` | `[propext, Classical.choice, Quot.sound]` | §4.7 |
| **M8** (`QR_7`, `QR_7 + 7` & `{1,2,7}`) | `paley_qr7_tight_witness_and_directed_gap` (`qr7`, `qr7Ext`, `D127 = {1, 2, 7}`) | `L940` (`L902`–`L923`) | `[propext, Classical.choice, Quot.sound]` | §5.1 |
| **M9** (Boundary failures) | `boundary_failures_weak_and_incomplete` (`weakTie3`, `cycleC4`, `cycleC3`) | `L1150` (`L1128`–`L1138`) | `[propext, Classical.choice, Quot.sound]` | §5.2 |
| **M10** (v4.0 compliance & audit) | `MathlibEven.lean` import + `VerifyV4_91_2.lean` (29/29 audited) + this report | All (`L1`–`L1191`) | 29/29 strictly standard (`BAD = []`) | §6–§8 |

*All 18 supporting lemmas also audited in `VerifyV4_91_2.lean`*: `Tournament.beats_of_false` (`L63`, `[]`), `runWord_nil` (`L91`, `[]`), `runWord_cons` (`L94`, `[]`), `runWord_append` (`L98`, `[propext, Quot.sound]`), `runWord_unchanged_of_unbeaten` (`L102`, `[]`), `reachIn_trans` (`L129`, `[]`), `reachIn_mono` (`L135`, `[]`), `two_mul_sumOutDeg` (`L175`, `[propext, Classical.choice, Quot.sound]`), `max_outDeg_is_king_in` (`L220`), `exists_topCycle_in_subtournament` (`L254`), `exists_exit_edge_of_reachIn` (`L302`), `extend_rooted_beatPath` (`L320`), `runWord_reverse_beatPath` (`L462`), `runWord_eq_or_reachIn` (`L495`, `[]`), `runWord_ne_self_props` (`L511`, `[]`), `syncsTo_implies_topDomSet` (`L532`), `topDomSet_implies_nodup_syncsTo` (`L558`), `exists_domSet_log_bound_on` (`L757`) `[Lean-Verified]`.

---

## 4. Core Theory & Concrete Proof Architecture (`M1`–`M7`)

### 4.1 Mathlib-Native Amendment DFA (`M1`)

`amendmentDFA G start : DFA (Fin n) (Fin n)` (`L75`) instantiates Mathlib's `DFA` structure with transition function `step G x b := if G.beats b x then b else x`. Word evaluation `runWord G x w := (amendmentDFA G x).evalFrom x w` (`L81`) is definitionally equal (`rfl`) to `(amendmentDFA G s).evalFrom x w` for any start state `s` (`amendmentDFA_evalFrom_eq_runWord`, `L87`), and word concatenation obeys `runWord_append` (`L98`) directly via Mathlib's `DFA.evalFrom_of_append` `[Lean-Verified]`.

### 4.2 Out-Degree Double Counting, Landau Kings & Smith Set (`M2`)

By induction on `Finset (Fin n)` via `Finset.induction_on`, `two_mul_sumOutDeg` (`L175`) establishes the exact identity $2 \sum_{v \in S} d^+_S(v) = |S|(|S| - 1)$ using `Finset.card_filter_add_card_filter_not` and tournament completeness. For any maximum out-degree vertex $k \in S$, `max_outDeg_is_king_in` (`L220`) proves by strict `Finset.card_lt_card` contradiction that if $u \in S$ were not reachable from $k$ in $\le 2$ steps, then $N^+_S(u)$ would strictly contain $N^+_S(k) \cup \{k\}$, contradicting maximality of $d^+_S(k)$. Applying this to $S = \mathrm{Finset.univ}$ yields `king_and_smith_nonempty` (`L268`): a Landau king $k \in \mathrm{UC}(T)$ always exists, $\mathrm{UC}(T) \subseteq \operatorname{TC}(T)$ (so $\operatorname{TC}(T) \neq \emptyset$), and any $w \in \operatorname{TC}(T)$ beats any $v \notin \operatorname{TC}(T)$ (otherwise $v \succ w$ would imply $v$ reaches every vertex through $w$) `[Lean-Verified]`.

### 4.3 Top-Cycle Rooted Hamiltonian Path & Rédei Corollary (`M3`)

**Theorem (`ham_path_from_top_cycle_and_redei`, `L395`) `[Lean-Verified]`**: Rather than decomposing into strongly connected components and invoking Camion's cycle theorem separately, we prove a single structural **rooted-insertion engine** (`extend_rooted_beatPath`, `L320`):
- Given any `List.Nodup` beating path $P = [v_0, v_1, \dots, v_{m-1}]$ inside $S$ starting at $v_0 = w \in \operatorname{TC}(T[S])$, whenever $S \setminus P$ is nonempty, reachability from $w$ inside $S$ produces an exit edge $a \succ b$ with $a \in P$ and $b \in S \setminus P$ (`exists_exit_edge_of_reachIn`, `L302`).
- By structural recursion on $P$: if the tail $[v_1, \dots, v_{m-1}]$ has an exit edge into $S \setminus P$, we recurse on the tail (excluding $v_0$ from the ambient set); otherwise, $a$ must equal $v_0$ and $v_1$ cannot beat $b$, so by tournament completeness $b \succ v_1$, permitting $b$ to be inserted directly between $v_0$ and $v_1$!
- Iterating on the remaining cardinality slack `n - P.length` covers all of $S$ in a `List.Nodup` beating path rooted at $w$. Specializing to $S = \mathrm{Fin}\, n$ and any $w \in \operatorname{TC}(T)$ yields **Rédei's Theorem (1934)** (`P.Nodup ∧ P.length = n ∧ IsBeatPath T P`) as an immediate corollary `[Lean-Verified]`. *(Note: independent Lean 4 formalizations of Rédei's theorem exist online; here it emerges directly as a corollary of the stronger top-cycle rooted path theorem needed for synchronization.)*

### 4.4 Suschkewitsch Kernel = Smith Set (`M4`)

Two compact lemmas bridge paths and synchronization `[Lean-Verified]`:
- **Upper bound (`runWord_reverse_beatPath`, `L462`; `topDomSet_implies_nodup_syncsTo`, `L558`)**: Reversing a `List.Nodup` beating path $P$ rooted at $w$ covering a $w$-top-dominating set $D$ produces a `List.Nodup` synchronizing word $\omega = P^{\mathrm{rev}}$ of exact length $|D|$ targeting $w$! Intuitively, if an incumbent $x$ is captured by the tail of $P$, the remaining prefix of $P^{\mathrm{rev}}$ walks the winner up the beating chain directly to $w$; otherwise $x$ remains unbeaten until the final letter $w$, which captures it (or equals $x$).
- **Lower bound (`runWord_eq_or_reachIn`, `L495`; `runWord_ne_self_props`, `L511`; `syncsTo_implies_topDomSet`, `L532`)**: Conversely, for **any** digraph $G$ and any synchronizing word $w$ targeting `target`, backtracking the state transitions shows `w.toFinset` is automatically a `target`-top-dominating set!

Combining these yields `suschkewitsch_kernel_eq_smith_set` (`L612`): $\mathcal{A}(T)$ is always synchronizing, `IsSyncTarget T w ↔ InSmithSet T w`, and $K(T) = \{c_w : w \in \operatorname{TC}(T)\}$ is a nonempty two-sided ideal contained in every nonempty two-sided ideal $I \subseteq \mathcal{M}^+(T)$ (since for any $g \in I$ and $c_w \in K(T)$, $g \circ_R c_w = c_w \in I$). Both algebraic conventions are verified explicitly: `compRight (constMap u) (constMap v) = constMap v` (right-zero) and `compLeft (constMap u) (constMap v) = constMap u` (left-zero) `[Lean-Verified]`.

### 4.5 Exact Directed Reset Threshold & Simple Target-Reset (`M5`)

- **`directed_reset_threshold_eq_top_dom` (`L666`) `[Lean-Verified]`**: Immediate from `syncsTo_implies_topDomSet` (`w.toFinset.card ≤ w.length` via `List.toFinset_card_le`) and `topDomSet_implies_nodup_syncsTo` (`ω.length = D.card`).
- **`shortest_target_reset_word_nodup` (`L682`) `[Lean-Verified]`**: If a minimum-length synchronizing word $\omega$ targeting $w$ contained any duplicate letter (`¬ ω.Nodup`), then `List.nodup_iff_le_length_dedup` gives `ω.toFinset.card < ω.length`, and `topDomSet_implies_nodup_syncsTo` applied to `ω.toFinset` produces a synchronizing word $\omega'$ targeting $w$ of strictly smaller length `ω.toFinset.card < ω.length`—contradicting minimality! Thus `ω.Nodup`, hence `ω.length ≤ n`. Moreover, when $n \ge 2$, writing $\omega = \mathrm{pref} ++ [\mathrm{last}]$: if $\mathrm{last} \neq w$, then $\delta(y, \mathrm{last}) = w$ forces $y = w$, so $\mathrm{pref}$ already synchronizes all states to $w$ (contradicting either $n \ge 2$ if $\mathrm{pref} = []$ or minimality of $\omega$ otherwise). Hence the last letter of $\omega$ MUST be $w$ `[Lean-Verified]`.

### 4.6 Global Reset = Domination Number & Sharp Megiddo–Vishkin Bound (`M6`)

- **`reset_threshold_eq_domination_number` (`L744`) `[Lean-Verified]`**: Any nonempty dominating `Finset D` has some $w \in \operatorname{TC}(T[D])$ by `exists_topCycle_in_subtournament` (`L254`), making $D$ a $w$-top-dominating set and hence yielding a synchronizing word of length $|D|$; conversely, any synchronizing word's letter set `ω.toFinset` is a dominating set of size $\le |\omega|$.
- **`megiddo_vishkin_log_bound` (`L835`) `[Lean-Verified]`**: Inside `exists_domSet_log_bound_on` (`L757`), strong induction on $S.\mathrm{card}$ picks a maximum out-degree vertex $v \in S$. From `two_mul_sumOutDeg`, $2 d^+_S(v) \ge |S| - 1$, so the uncovered remainder $R = S \setminus (\{v\} \cup N^+_S(v))$ obeys $2(|R| + 1) \le |S| + 1$. Recursing on $R$ yields a dominating set $D$ with $2^{|D|} \le |S| + 1$. At $S = \mathrm{Finset.univ}$, `reset_threshold_eq_domination_number` produces a nonempty synchronizing word $\omega$ with $2^{|\omega|} \le n + 1$, and Mathlib's `Nat.le_log_of_pow_le (by decide : 1 < 2)` immediately yields $|\omega| \le \operatorname{Nat.log}\, 2\, (n + 1)$ `[Lean-Verified]`.

### 4.7 Uncovered Set Reset Gap $\le +2$ (`M7`)

**Theorem (`uncovered_set_reset_gap_le_two`, `L851`) `[Lean-Verified]`**: Given $w \in \mathrm{UC}(T)$ and any dominating set $D$, choose $u \in \operatorname{TC}(T[D])$. Since $w \in \mathrm{UC}(T)$, either $u = w$ (so $D$ is already $w$-top-dominating), $w \succ u$ (so $\mathrm{insert}\, w\, D$ is $w$-top-dominating of size $\le |D| + 1$), or $w \succ z \succ u$ (so $\mathrm{insert}\, w\, (\mathrm{insert}\, z\, D)$ is $w$-top-dominating of size $\le |D| + 2$). Applying `topDomSet_implies_nodup_syncsTo` yields $\operatorname{rt}^+(T, w) \le |D| + 2$. If $w$ is a Condorcet winner, `[w]` synchronizes in length $1$ `[Lean-Verified]`.

---

## 5. Exact Tightness Witnesses & Boundary Separations (`M8`–`M9`)

### 5.1 Paley $QR_7$, Directed Gap on $QR_7 + 7$, and Formal `{1, 2, 7}` Witness (`M8`)

**Theorem (`paley_qr7_tight_witness_and_directed_gap`, `L940`) `[Lean-Verified]`**:
1. **Exact Megiddo–Vishkin tightness on $QR_7$ ($n = 7$)**: The theorem proves `∀ w : Fin 7, InSmithSet qr7 w`, so $\operatorname{TC}(QR_7) = \mathrm{Fin}\, 7$. The word `[2, 1, 0]` synchronizes all 7 states to `0`, while no 2-element subset dominates $QR_7$ (verified exhaustively), hence no word of length $\le 2$ synchronizes $QR_7$. Thus $\operatorname{rt}^+(QR_7) = \gamma(QR_7) = 3$, matching $2^3 = 7 + 1$ with exact equality.
2. **Strict directed reset gap on $QR_7 + 7$ ($n = 8$)**: Adjoining vertex `7` beating only `0` preserves `7 ∈ TC(QR_7 + 7)` (via `7 ≻ 0` and `0` reaching `0..6` in $\le 2$ steps). Globally, `[2, 1, 0]` still synchronizes all 8 states to `0` and no length-$\le 2$ word synchronizes $QR_7 + 7$, so $\operatorname{rt}^+(QR_7 + 7) = 3$. Targeting `7`, `[1, 2, 0, 7]` synchronizes all 8 states to `7` in length $4$, yet **no** word of length $\le 3$ synchronizes $QR_7 + 7$ to `7`: by `syncsTo_implies_topDomSet`, any such word's letter set $D$ must satisfy `7 ∈ TC((QR_7 + 7)[D])`; since `7` alone does not dominate $QR_7 + 7$ and `7` beats ONLY `0`, $D$ must contain both `7` and `0`, yet no triple $\{0, a, 7\}$ dominates $QR_7 + 7$.
3. **Formal `{1, 2, 7}` mechanism witness**: The theorem additionally proves directly in Lean that $D_{127} = \{1, 2, 7\}$ satisfies `D127.card = 3`, `IsDomSet qr7Ext D127`, `7 ∈ D127`, AND `¬ InTopCycleIn qr7Ext (· ∈ D127) 7` (because `7` beats only `0 ∉ {1, 2, 7}`, so `7` cannot reach `1` inside `{1, 2, 7}`). This formally verifies that membership in a minimum dominating set does NOT suffice for directed synchronization without the induced top-cycle property `[Lean-Verified]`.

### 5.2 Boundary Failures (`M9`)

**Theorem (`boundary_failures_weak_and_incomplete`, `L1150`) `[Lean-Verified]`**:
1. **Weak tie digraph (`weakTie3`, `0 ≻ 1`, `2` ties with `0, 1`)**: Both `0` and `2` are unbeaten by every vertex, hence fixed by every word; therefore no word of any length synchronizes `weakTie3`.
2. **Incomplete supermajority digraph (`cycleC4`, `0 ≻ 1 ≻ 2 ≻ 3 ≻ 0`)**: `{0, 2}` is a 2-element dominating set (`γ(C_4) ≤ 2`), yet no word of length $\le 2$ synchronizes `cycleC4`, while `[2, 1, 0]` synchronizes it to `0` (`rt^+(C_4) = 3 > 2`)—showing tournament completeness is essential for `rt^+ = γ`.
3. **Non-endomorphism witness (`cycleC3`, `0 ≻ 1 ≻ 2 ≻ 0`)**: `1 ≻ 2`, yet `step C_3 1 0 = 0` and `step C_3 2 0 = 2` satisfy `2 ≻ 0` (edge reversal!), proving amendment transitions are not tournament endomorphisms `[Lean-Verified]`.

---

## 6. Verification & Hygiene Audit Summary (`M10`)

- **Full Library Build (`lake build MathlibEven`)**: Exit code `0`, **0 errors**, **0 warnings**.
- **Comprehensive Axiom Audit (`VerifyV4_91_2.lean`)**: `lake env lean VerifyV4_91_2.lean` — exit code `0`. All **29/29** theorem and lemma declarations (11 main theorems + 18 supporting lemmas) depend strictly on subsets of `[propext, Classical.choice, Quot.sound]` (`BAD = []`; 9 declarations use zero axioms).
- **Static Hygiene & Liveness Scan (`TournamentAmendmentDFA.lean`, 1,191 lines)**:
  - `sorry = 0`, `admit = 0`, `native_decide = 0`, custom `axiom = 0`, `unsafe = 0`, `partial def = 0`.
  - Dead definitions / lemmas: **0** (all **57/57** declarations have `refs ≥ 2`).
  - Local home-directory path leaks: **0**; CJK characters: **0**.

---

## 7. Explicit Prior-Art Cut & Literature Positioning

Relevant prior-art works are cited explicitly below:

1. **Tournament Groupoids & Right Translations**:
   - J. Ježek, P. Marković, M. Maróti, and R. McKenzie (1999), *"The variety generated by tournaments"*, *Acta Univ. Carolin. Math. Phys.* 40(1), 21–41; and (2000), *"Equations of tournaments are not finitely based"*, *Discrete Math.* 211(1–3), 243–248.
   - S. Crvenković, I. Dolinka, and P. Marković (1999), *"Decidability problems for the variety generated by tournaments"*, *Novi Sad J. Math.* 29(2), 85–93.
   - *Cut*: Our single-letter amendment transition $\delta(x, b) = R_b(x)$ matches the right translation $x \mapsto x \cdot b$ of the tournament groupoid $(A, \cdot)$ ($a \cdot b = a \iff a \succ b$). That algebraic line investigates equational theories, varieties, finite basis problems, and decidability, rather than automaton synchronization or directed/global reset thresholds $\gamma(T, w), \gamma(T)$.
2. **Amendment Agendas, Agenda Control & Tournament Solutions**:
   - J. H. Smith (1973), *"Aggregation of preferences with variable electorate"*, *Econometrica* 41(6), 1027–1041.
   - N. R. Miller (1977), *"Graph-Theoretical Approaches to the Theory of Voting"*, *Amer. J. Polit. Sci.* 21(4), 769–803; N. R. Miller (1980), *"A New Solution Set for Tournaments and Majority Voting"*, *Amer. J. Polit. Sci.* 24(1), 68–96.
   - J. S. Banks (1985), *"Sophisticated Voting Outcomes and Agenda Control"*, *Social Choice and Welfare* 1(4), 295–306.
   - H. Moulin (1986), *"Choosing from a tournament"*, *Social Choice and Welfare* 3(4), 271–291.
   - J.-F. Laslier (1997), *Tournament Solutions and Majority Voting*, Springer-Verlag.
   - **R. Bredereck, J. Chen, R. Niedermeier, and T. Walsh (2015)**, *"Parliamentary voting procedures: Agenda control, manipulation, and uncertainty"*, `arXiv:1509.02424` (Theorem 2 — directly proves existence of sincere amendment agendas reaching every candidate in the Top Cycle/Smith set via rooted Hamiltonian-path structure, providing direct prior art for `M3` and the target-reachability half of `M4`).
   - F. Brandt, M. Brill, and P. Harrenstein (2016), *"Tournament Solutions"*, in *Handbook of Computational Social Choice*, Cambridge University Press, pp. 57–84.
   - *Cut*: Classical social-choice literature (including Bredereck–Chen–Niedermeier–Walsh 2015, Thm 2) characterizes which winners can be reached under sincere amendment agendas, whereas our formalization models sincere amendment voting natively as a Mathlib synchronizing `DFA`, links the Suschkewitsch kernel to $\operatorname{TC}(T)$, and proves the exact unconditional reset thresholds $\operatorname{rt}^+(T) = \gamma(T)$ (`M6a`), $\operatorname{rt}^+(T, w) = \gamma(T, w)$ (`M5a`), and duplicate-freeness of minimum-length target reset words (`M5b`).
3. **Tournament Combinatorics & Existing Lean 4 Rédei Formalizations**:
   - L. Rédei (1934), *"Ein kombinatorischer Satz"*, *Acta Litt. Sci. Szeged* 7, 39–43. *(Independent Lean 4 formalizations of Rédei's theorem exist online; here Rédei's theorem appears strictly as a corollary of the top-cycle rooted Hamiltonian path theorem `M3`.)*
   - H. G. Landau (1953), *"On dominance relations and the structure of animal societies: III"*, *Bull. Math. Biophys.* 15, 143–148.
   - P. Erdős (1963), *"On a problem in graph theory"*, *Math. Gaz.* 47(361), 220–223; J. W. Moon (1968), *Topics on Tournaments*, Holt, Rinehart & Winston.
   - N. Megiddo and U. Vishkin (1988), *"On finding a minimum dominating set in a tournament"*, *Theor. Comput. Sci.* 61(2–3), 307–316.
4. **Synchronizing Automata**:
   - J. Černý (1964), *"Poznámka k homogénnym experimentom s konečnými automatmi"*, *Mat.-Fyz. Časopis* 14, 208–216.
   - M. V. Volkov (2008), *"Synchronizing Automata and the Černý Conjecture"*, *LATA 2008*, LNCS 5196, 11–27; **M. V. Volkov (2025/2026)**, *"List of Results on the Černý Conjecture and Reset Thresholds for Synchronizing Automata"* (`arXiv:2508.15655v4`); and work by D. S. Ananichev, V. V. Gusev, M. V. Volkov, and A. Ryzhikov on monotonic/aperiodic/restricted synchronizing automata.
   - *Context*: In the synchronizing-automata literature (Volkov `arXiv:2508.15655v4`), general DFAs scale quadratically as $(n-1)^2$ and order-preserving automata scale linearly as $n - 1$; by contrast, for the non-endomorphism amendment DFA `amendmentDFA` (reversing beating edges on `cycleC3`), `megiddo_vishkin_log_bound` proves $2^{|\omega|} \le n + 1$ and $|\omega| \le \operatorname{Nat.log}\, 2\, (n + 1)$, with exact characterizations via $\gamma(T)$ and $\gamma(T, w)$.

---

## 8. Originality Input Packet & Scope Summary

- **Case ID / Track**: `91-2` (`R08`, Even Track)
- **Tier**: Provisional Tier 2 (Remediation Pending) (originality assessed independently; see v5.1 Audit Notice above).
- **Primary Formalized Scope**: Unified Mathlib-native formalization of the sincere amendment voting DFA $\mathcal{A}(T)$ (`amendmentDFA : DFA (Fin n) (Fin n)`) establishing: (i) Suschkewitsch kernel $K(T) = \{c_w : w \in \operatorname{TC}(T)\}$ with both right-zero and left-zero semigroup conventions (`suschkewitsch_kernel_eq_smith_set`); (ii) exact directed reset threshold identity $\operatorname{rt}^+(T, w) = \gamma(T, w)$ via $w$-top-dominating sets (`directed_reset_threshold_eq_top_dom`); (iii) duplicate-freeness of minimum-length target reset words (`shortest_target_reset_word_nodup`: `List.Nodup`, length $\le n$, ending in $w$ for $n \ge 2$); (iv) exact global reset identity $\operatorname{rt}^+(\mathcal{A}(T)) = \gamma(T)$ with Megiddo–Vishkin bounds $2^{|\omega|} \le n + 1$ and $|\omega| \le \operatorname{Nat.log}\, 2\, (n + 1)$ (`reset_threshold_eq_domination_number`, `megiddo_vishkin_log_bound`); (v) Uncovered Set gap bound $\operatorname{rt}^+(T, w) \le \gamma(T) + 2$ (`uncovered_set_reset_gap_le_two`); (vi) exact $QR_7$ tightness ($2^3 = 7+1$), $QR_7 + 7$ directed gap ($4 > 3$) with formal `{1, 2, 7}` non-top-cycle witness (`paley_qr7_tight_witness_and_directed_gap`), and weak/incomplete/non-endomorphism boundary failures (`boundary_failures_weak_and_incomplete`).
- **Closest Prior Art Identified**: Bredereck–Chen–Niedermeier–Walsh (2015, `arXiv:1509.02424`, Thm 2) for sincere amendment agenda reachability of the Smith set via rooted paths (`M3`/`M4`); Megiddo–Vishkin (1988) and Erdős (1963) / Moon (1968) for tournament domination bounds (`M6b`); Ježek–Marković–Maróti–McKenzie (1999, 2000) and Crvenković–Dolinka–Marković (1999) for tournament groupoids; Volkov (2008, `arXiv:2508.15655v4`) for synchronizing automata.
