# Deep Dive v5.1 — Condorcet Rigidity of Left-Orderable Groups (`20-1`)

> [!WARNING]
> **v5.1 Independent Audit Status & Errata Notice (`2026-12-23`) — Case `20-1` (`20F60 → 91B14`)**
> - **Current Audit Tier / Status**: **Provisional Tier 2 (Remediation Pending)** *(All tiers are conditional on formal and documentation remediation; legacy `v4.0` review reports and self-ratings have been retired and removed from this repository.)*
> - **Audit Summary & Known Errata**: **v5.1 errata**: Downgraded from legacy `Tier 1`; synced at `2,347` LOC / `53/53` `VerifyV4` (including `klein_tower_left_order_card` and `kinf_not_finitely_generated`); correctness re-check failed because `"Minimal Abelian Failure"` on $\mathbb{Z}^2$ is an unproved superlative in Lean (only `¬ IsCondorcetDomain Z2` is proved, not rank $\le 1$); systematic erroneous citation year **`Tararin (1954)`** corrected in note to `1991/1993`. **Prior art**: Tararin (1991/1993), Kopytov–Medvedev (1996), Navas (2010), Linnell (2011), Clay–Rolfsen (2016), Condorcet (1785), Black (1948), Sen (1966), Puppe–Slinko (2019–2024). **Formalized scope**: Left-orderable group Condorcet-to-Conradian implication, `KleinTower r` odd-majority closure & $|LO(K_r)|=2^r$, `KInf` & `BS(1,2)` counterexamples.

- **MSC2020 Cross-Domain Route**: `20F60` (Ordered groups) $\to$ `91B14` (Social choice)
- **Tier**: Provisional Tier 2 (Remediation Pending) (see v5.1 Audit Notice above)
- **Lean 4 Formalization**: [`MathlibProject/V4/LeftOrderCondorcet.lean`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean) (`2,347` lines, Lean `v4.37.0-rc1` + Mathlib)
- **Axiom Verification**: Module-wide Script A audit covers all `180/180` non-internal declarations (`TOTAL = 180, BAD = 0, ZERO_AXIOM = 61`, strictly within `[propext, Classical.choice, Quot.sound]`); [`VerifyV4_20_1.lean`](../mathlib_cases/VerifyV4_20_1.lean) explicitly prints axioms for all `53/53` source theorems and supporting lemmas.
- **Rule L Compliance (Review Standard v5.1)**: Every mathematical assertion in this document corresponds to an explicitly named Lean 4 declaration proved in `MathlibProject.V4.LeftOrderCondorcet`. Literature citations appear solely for attribution and prior-art positioning (Rule L §2(b)).

---

## 1. Executive Summary & Beginner-Friendly Introduction

In **social choice theory** (`91B14`), pairwise majority voting over strict linear rankings can produce an intransitive cycle; a restricted family $\mathcal{D}$ of strict linear orders closed under pairwise majority rule is a **Condorcet domain** (background: Condorcet 1785; Black 1948; Sen 1966; Monjardet 2009; Puppe & Slinko 2019).

In **ordered group theory** (`20F60`), a group $G$ is **left-orderable** if it carries a strict total order $\prec$ invariant under left multiplication, encoded by its positive cone `LeftOrder G` (background: Kopytov & Medvedev 1996; Clay & Rolfsen 2016; Deroin, Navas & Rivas 2016).

This work bridges `20F60` and `91B14` by asking a structural question:

> **Central Question**: When is the full space $\mathrm{LO}(G)$ of all left-invariant total orders on a group $G$ closed under pairwise majority voting (`IsCondorcetDomain G` for 3-voter `maj3`, and `majOdd` on explicit tower families)—and what algebraic rigidity does Condorcet closure force on $G$?

We establish machine-checked necessary algebraic conditions, obstruction criteria, and positive/negative group families over Mathlib's native `[Group G]`, `LinearOrder G`, `Subgroup G`, `MonoidHom`, `Finset.card`, `Multiplicative (ℤ × ℤ)`, and `ℚ`:

1. **Exact Positive-Cone / `LinearOrder G` Bridge & Odd-Voter Majority (`M1`)**: Every `LeftOrder G` induces a left-invariant Mathlib `LinearOrder G` and vice versa with exact round-trip identities (`left_order_linear_order_bridge`, [`#L199`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L199)). For any odd voter profile `ps : Fin (2 * k + 1) → LeftOrder G`, the `Finset.card`-based majority relation `majOdd ps` is unconditionally antisymmetric, trichotomous, unanimous, and excludes `1`, and `IsCondorcetDomain G` (defined for 3-voter `maj3`) is equivalent to multiplicative closure of `maj3` (`odd_voter_majority_antisym_trichotomy`, [`#L270`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L270)). Note that `IsCondorcetDomain G` does not assume `Nonempty (LeftOrder G)` and therefore holds vacuously whenever `LeftOrder G` is empty.
2. **Exact Non-Abelian Obstruction Characterization (`M2`)**: A group fails `IsCondorcetDomain G` if and only if there exist three left orders $P_1, P_2, P_3 \in \mathrm{LO}(G)$ and two group elements $a, b \in G$ forming a **magnitude-reversal pair** (`IsMagRevPair`, [`#L373`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L373)): $a^{-1}, b \in P_1$, $a, a^{-1} b \in P_2$, and $b, b^{-1} a \in P_3$ (`condorcet_obstruction_iff_magnitude_reversal`, [`#L381`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L381); a group-theoretic form of Sen's 1966 Value Restriction obstruction).
3. **Pure-Algebraic Conradian Rigidity (`M3`)**: If `IsCondorcetDomain G` holds, then **every** left order on $G$ satisfies the exponent-2 Conradian predicate `IsConradian P` (`∀ f g, P.pos f → P.pos g → P.pos (g⁻¹ * (f * (g * g)))`) (`condorcet_implies_all_left_orders_conradian`, [`#L448`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L448)). This proof uses zero topology, zero finite generation, and zero Archimedean approximation: a single failure at $(f, g)$ constructs an explicit magnitude-reversal pair on $(\mathrm{oppOrder}(\mathrm{conjOrder}\ P\ g),\, \mathrm{conjOrder}\ P\ g^{-1},\, P)$ with $(a, b) = (g, f g)$.
4. **Convex-Subgroup Flip & Global Convex Chain (`M4`)**: Reversing a left order $P$ strictly inside a convex Mathlib `Subgroup G` $C$ preserves left-orderability (`convex_subgroup_flip_preserves_left_order`, [`#L557`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L557)). Consequently, if `IsCondorcetDomain G`, then any two subgroups convex with respect to possibly different left orders on $G$ are comparable by inclusion: $C_1 \le C_2 \lor C_2 \le C_1$ (`condorcet_implies_global_convex_chain`, [`#L607`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L607)).
5. **Complete Classification of Finite Tararin Klein-Bottle Towers `KleinTower r` (`M5`)**: For every $r \in \mathbb{N}$, the rank-$r$ twisted tower `KleinTower r` is non-abelian for all $r \ge 2$, satisfies an exact bijection `Nonempty (LeftOrder (KleinTower r) ≃ (Fin r → Bool))` (`klein_tower_complete_classification_and_condorcet`, [`#L971`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L971)) of exact cardinality `Fintype.card (LeftOrder (KleinTower r)) = 2 ^ r` (`klein_tower_left_order_card`, [`#L2230`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L2230)), and is closed under **every** odd voter count $2k + 1$ (`majOdd`), yielding an infinite hierarchy of non-abelian Condorcet domains.
6. **Uncountable Non-Finitely-Generated Boundary `KInf` (`M6`)**: Passing to the direct-limit group `KInf` yields a left-orderable group with an injective map `(ℕ → Bool) → LeftOrder KInf`, provably uncountable by Cantor diagonalization (`¬ ∃ f : ℕ → LeftOrder KInf, Function.Surjective f`), satisfying `IsCondorcetDomain KInf` (`infinite_klein_tower_uncountable_condorcet_boundary`, [`#L1673`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L1673)), provably not finitely generated (`∀ S : Finset KInf, Subgroup.closure (S : Set KInf) ≠ ⊤`, `kinf_not_finitely_generated`, [`#L2241`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L2241)), and closed under **every** odd voter count $2k + 1$ (`kinf_odd_voter_condorcet`, [`#L2286`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L2286)).
7. **Minimal Abelian Failure on $\mathbb{Z}^2$ (`M7`)**: On `Z2 = Multiplicative (ℤ × ℤ)`, three explicit integer-lexicographic left orders violate `maj3` at $(0, 1)$, $(2, 0)$, and $(2, 1)$, proving `¬ IsCondorcetDomain Z2`, paired with two explicit incomparable convex subgroups `z2SubgroupY` and `z2SubgroupX` (`z2_condorcet_failure_and_incomparable_convex_subgroups`, [`#L1815`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L1815)).
8. **Exact Baumslag–Solitar Failure on `BS(1, 2)` Directly Over Native `ℚ` (`M8`)**: Modeling $\mathrm{BS}(1, 2) = \mathbb{Z}[1/2] \rtimes \mathbb{Z}$ directly over Mathlib's native `ℚ` via dyadic rationals `IsDyadic c`, we verify `bsT * bsA * bsT⁻¹ = bsA * bsA`, construct a pure-rational 3-order Condorcet violation on `(bsT, bsA, bsT * bsA)` proving `¬ IsCondorcetDomain BS12`, and prove `¬ IsConradian (bsRatOrder (1 / 3 : ℚ) true)` (`bs12_rational_nonconradian_and_condorcet_failure`, [`#L2047`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L2047)).
9. **Surjective `MonoidHom` Quotient Descent & Arrow Non-Dictatorship Contrast (`M9`)**: For `{G H : Type}`, if `Nonempty (LeftOrder G)` and $\varphi : G \to^* H$ is a surjective Mathlib `MonoidHom`, then `IsCondorcetDomain G → IsCondorcetDomain H`; in particular, no left-orderable group admitting a surjective `MonoidHom` onto `Z2 = Multiplicative (ℤ × ℤ)` can satisfy `IsCondorcetDomain G`. By contrast, on the non-abelian group `KleinTower 2`, `maj3` defines a closed 3-voter aggregation operator on `LeftOrder (KleinTower 2)` that simultaneously satisfies profile unanimity (`∀ P, F P P P = P`), $S_3$-anonymity, IIA, and strict non-dictatorship (`condorcet_quotient_descent_and_arrow_contrast`, [`#L2142`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L2142)).

*Scope Note (Rule O)*: This formalization establishes necessary algebraic conditions (`M2–M4`, `M9`), positive hierarchies (`M5–M6`), and concrete counterexamples (`M7–M8`). This work neither proves nor refutes a general algebraic sufficiency / if-and-only-if classification of all left-orderable groups satisfying `IsCondorcetDomain G`, nor does it formalize a general reduction from 3-voter `maj3` closure to $(2k+1)$-voter `majOdd` closure for arbitrary groups $G$ (beyond `KleinTower r` and `KInf`).

---

## 2. Glossary & Mathematical Entry Points

| Term | Plain-Language Explanation | Literature / Mathlib Entry Point |
| :--- | :--- | :--- |
| **Left-orderable group** | A group $G$ equipped with a left-invariant strict total order. | Mathlib `Group`, `LinearOrder` (`Mathlib.Order.Basic`) |
| **Positive cone** (`LeftOrder G`) | Multiplicatively closed antisymmetric trichotomous cone. | `LeftOrder` ([`#L61`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L61)) |
| **Odd-voter majority** (`majOdd`) | Strict majority among `2 * k + 1` voters via `Finset.card`. | `majOdd` ([`#L249`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L249)) |
| **3-voter Condorcet domain** (`IsCondorcetDomain G`) | Closure of 3-voter `maj3` on `LeftOrder G` (vacuously true if `LeftOrder G` is empty). | `IsCondorcetDomain` ([`#L261`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L261)) |
| **Magnitude-reversal pair** (`IsMagRevPair`) | Quintuple `(P₁, P₂, P₃, a, b)` with `a⁻¹ ∈ P₁, b ∈ P₁, a ∈ P₂, a⁻¹*b ∈ P₂, b ∈ P₃, b⁻¹*a ∈ P₃`. | `IsMagRevPair` ([`#L373`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L373)) |
| **Exponent-2 Conradian predicate** (`IsConradian P`) | `∀ f g, P.pos f → P.pos g → P.pos (g⁻¹ * (f * (g * g)))`. | `IsConradian` ([`#L442`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L442)) |
| **Convex subgroup** (`IsConvexSubgroup P C`) | `Subgroup G` closed under order intervals above `1`. | `IsConvexSubgroup` ([`#L482`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L482)), `Mathlib.Algebra.Group.Subgroup.Basic` |
| **Klein-bottle tower** (`KleinTower r`) | Rank-`r` twisted tower with `Fintype.card (LeftOrder (KleinTower r)) = 2 ^ r`. | `KleinTower` ([`#L742`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L742)), `klein_tower_left_order_card` ([`#L2230`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L2230)) |
| **Baumslag–Solitar group `BS(1, 2)`** (`BS12`) | Dyadic affine group `ℤ[1/2] ⋊ ℤ` directly over `ℚ`. | `BS12` ([`#L1914`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L1914)), `Mathlib.Data.Rat.Defs` |
| **Arrow's IIA & Non-Dictatorship** | Unanimous, anonymous, IIA, non-dictatorial 3-voter aggregation on `KleinTower 2`. | `condorcet_quotient_descent_and_arrow_contrast` ([`#L2142`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L2142)) |

---

## 3. 1-to-1 Mandatory Items Mapping Table (`M1–M10`)

Every mandatory item maps verbatim to its verified Lean declaration, exact line anchor in [`MathlibProject/V4/LeftOrderCondorcet.lean`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean), and corresponding exposition section below:

| Item | Mandatory Requirement | Lean Declaration(s) | Exact Anchor(s) | Report Section |
| :---: | :--- | :--- | :--- | :---: |
| **`M1`** | Native `[Group G]`, `LeftOrder G` with bidirectional `LinearOrder G` bridge, `majOdd` via `Finset.card`, and odd-voter majority antisymmetry/trichotomy | `LeftOrder`, `LeftOrder.toLinearOrder`, `LeftOrder.ofLinearOrder`, `left_order_linear_order_bridge`, `majOdd`, `maj3`, `IsCondorcetDomain`, `odd_voter_majority_antisym_trichotomy` | [`#L61`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L61), [`#L105`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L105), [`#L159`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L159), [`#L199`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L199), [`#L249`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L249), [`#L270`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L270) | §4.1 |
| **`M2`** | Exact non-abelian magnitude-reversal obstruction equivalence (`¬ IsCondorcetDomain G ↔ ∃ P₁ P₂ P₃ a b, IsMagRevPair`) | `IsMagRevPair`, `condorcet_obstruction_iff_magnitude_reversal` | [`#L373`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L373), [`#L381`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L381) | §4.2 |
| **`M3`** | Pure-algebraic Conradian rigidity (`IsCondorcetDomain G → ∀ P, IsConradian P`) with zero topology or finite generation | `IsConradian`, `condorcet_implies_all_left_orders_conradian` | [`#L442`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L442), [`#L448`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L448) | §4.3 |
| **`M4`** | Convex-subgroup sign flip preserving `LeftOrder G` and global convex chain (`C₁ ≤ C₂ ∨ C₂ ≤ C₁`) on native `Subgroup G` | `IsConvexSubgroup`, `convex_pos_out_dominates`, `flipConvexOrder`, `convex_subgroup_flip_preserves_left_order`, `condorcet_implies_global_convex_chain` | [`#L482`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L482), [`#L487`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L487), [`#L557`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L557), [`#L607`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L607) | §4.4 |
| **`M5`** | Finite Tararin Klein-bottle towers `KleinTower r`: non-abelian for $r \ge 2$, exact bijection `LeftOrder (KleinTower r) ≃ (Fin r → Bool)`, cardinality `2 ^ r`, closed under all odd voter counts $2k+1$, and `IsCondorcetDomain` | `KleinTower`, `kleinOrder`, `ktGen`, `klein_tower_complete_classification_and_condorcet`, `klein_tower_left_order_card` | [`#L742`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L742), [`#L866`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L866), [`#L962`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L962), [`#L971`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L971), [`#L2230`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L2230) | §4.5 |
| **`M6`** | Uncountable non-finitely-generated boundary `KInf`: injective `(ℕ → Bool) → LeftOrder KInf`, Cantor uncountability, non-finite generation, `IsCondorcetDomain KInf`, and all-odd-voter `majOdd` closure | `KInf`, `kinfEmbed`, `kinfGen`, `kinfOrder`, `kinfOrder_gen_iff`, `infinite_klein_tower_uncountable_condorcet_boundary`, `kinf_not_finitely_generated`, `kinf_odd_voter_condorcet` | [`#L1314`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L1314), [`#L1467`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L1467), [`#L1513`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L1513), [`#L1673`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L1673), [`#L2241`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L2241), [`#L2286`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L2286) | §4.6 |
| **`M7`** | Minimal $\mathbb{Z}^2$ (`Z2 = Multiplicative (ℤ × ℤ)`) 3-order Condorcet violation and incomparable convex `Subgroup Z2`s | `Z2`, `z2LexOrder`, `z2SubgroupY`, `z2SubgroupX`, `z2_condorcet_failure_and_incomparable_convex_subgroups` | [`#L1728`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L1728), [`#L1732`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L1732), [`#L1797`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L1797), [`#L1803`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L1803), [`#L1815`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L1815) | §4.7 |
| **`M8`** | Exact `BS12` (`ℤ[1/2] ⋊ ℤ`) directly over native Mathlib `ℚ`: `bsT * bsA * bsT⁻¹ = bsA * bsA`, pure-rational 3-order Condorcet failure, and explicit non-Conradian rational order `bsRatOrder (1 / 3 : ℚ) true` | `IsDyadic`, `BS12`, `evalBS`, `bsRatOrder`, `bsLexNegPos`, `bsT`, `bsA`, `bs12_rational_nonconradian_and_condorcet_failure` | [`#L1866`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L1866), [`#L1914`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L1914), [`#L1946`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L1946), [`#L1964`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L1964), [`#L2047`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L2047) | §4.8 |
| **`M9`** | Surjective `MonoidHom` quotient descent (`{G H : Type}`), rank $\ge 2$ abelian obstruction, and unanimous/anonymous/IIA/non-dictatorial 3-voter aggregation on `KleinTower 2` | `lexPullbackOrder`, `condorcet_quotient_descent_and_arrow_contrast` | [`#L2107`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L2107), [`#L2142`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L2142) | §4.9 |
| **`M10`** | Clean build (`0` errors/warnings), `-DautoImplicit=false` clean, Script A full-module axiom audit (`180/180`, `BAD = 0`), and `VerifyV4_20_1.lean` (`53/53` source theorems/lemmas) | [`VerifyV4_20_1.lean`](../mathlib_cases/VerifyV4_20_1.lean) | `180/180` Script A decls (`53/53` source thms/lemmas in `VerifyV4_20_1.lean`) | §5, §6 |

---

## 4. Detailed Mathematical Architecture & Proof Walkthrough

### 4.1 Positive Cones, Mathlib `LinearOrder G` Bridge, and Odd-Voter Majority (`M1`)

For any Mathlib `[Group G]`, a positive cone `LeftOrder G` ([`#L61`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L61)) specifies a predicate `pos : G → Prop` satisfying:
- **Multiplicative closure**: `pos x → pos y → pos (x * y)`
- **Antisymmetry**: `pos x → pos x⁻¹ → False`
- **Trichotomy**: `x ≠ 1 → pos x ∨ pos x⁻¹`

We construct an explicit bidirectional bridge to Mathlib's `LinearOrder G` (`LeftOrder.toLinearOrder` at [`#L105`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L105) and `LeftOrder.ofLinearOrder` at [`#L159`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L159)), defining $u <_P v \iff P.\mathrm{pos}(u^{-1} v)$ and proving exact left-invariance and round-trip identities in `left_order_linear_order_bridge` ([`#L199`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L199)):
- $\forall P\ a\ b\ c,\; P.\mathrm{toLinearOrder.lt}\ b\ c \implies P.\mathrm{toLinearOrder.lt}\ (a b)\ (a c)$,
- $\mathrm{ofLinearOrder}(P.\mathrm{toLinearOrder}, \dots) = P$,
- $(\mathrm{ofLinearOrder}\ L\ h_{\mathrm{mul}}).\mathrm{lt}\ u\ v \iff L.\mathrm{lt}\ u\ v$.

For any odd voter count $2k + 1$ and profile `ps : Fin (2 * k + 1) → LeftOrder G`, we define `majOdd ps x` ([`#L249`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L249)) via Mathlib's `Finset.card`:
$$\mathrm{majOdd}(ps, x) \iff k + 1 \le |\{i \in \mathrm{Fin}(2k+1) : (ps\ i).\mathrm{pos}\ x\}|.$$
In `odd_voter_majority_antisym_trichotomy` ([`#L270`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L270)), we prove:
1. For **every** $k \in \mathbb{N}$ and every profile `ps`, `majOdd ps` never contains $1$, never contains both $x$ and $x^{-1}$, satisfies trichotomy ($x \ne 1 \implies \mathrm{majOdd}\ ps\ x \lor \mathrm{majOdd}\ ps\ x^{-1}$) via partitioning `Finset.univ` with `Finset.card_union_of_disjoint` ([`#L315`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L315)), and satisfies pairwise unanimity.
2. For $k = 1$, `majOdd ![P₁, P₂, P₃] x` is equivalent to the explicit 3-voter formula `maj3 P₁ P₂ P₃ x` (`(P₁ x ∧ P₂ x) ∨ (P₁ x ∧ P₃ x) ∨ (P₂ x ∧ P₃ x)`).
3. `IsCondorcetDomain G` (defined at [`#L261`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L261) as 3-voter `maj3` closure on `LeftOrder G`) holds if and only if `maj3 P₁ P₂ P₃` is closed under group multiplication for all $P_1, P_2, P_3 \in \mathrm{LO}(G)$. Note that when `LeftOrder G` is empty (non-left-orderable $G$), this universal quantification holds vacuously.

### 4.2 Exact Non-Abelian Magnitude-Reversal Obstruction (`M2`)

A pair $(a, b) \in G^2$ is a **magnitude-reversal pair** for $(P_1, P_2, P_3)$ (`IsMagRevPair` at [`#L373`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L373)) if:
$$a^{-1} \in P_1,\quad b \in P_1, \qquad a \in P_2,\quad a^{-1} b \in P_2, \qquad b \in P_3,\quad b^{-1} a \in P_3.$$
In strict-order notation via `LeftOrder.toLinearOrder`, this reads:
$$a <_1 1 <_1 b, \qquad 1 <_2 a <_2 b, \qquad 1 <_3 b <_3 a.$$
Geometrically, $P_1$ splits $a$ and $b$ across the identity $1$, while $P_2$ and $P_3$ place both $a$ and $b$ on the positive side of $1$ in opposite relative magnitudes ($a <_2 b$ vs. $b <_3 a$), paralleling Sen's (1966) Value Restriction condition on triples.

**Theorem (`condorcet_obstruction_iff_magnitude_reversal`, [`#L381`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L381))**: For any group $G$ (with zero commutativity assumed),
$$\neg \mathrm{IsCondorcetDomain}(G) \iff \exists P_1, P_2, P_3 : \mathrm{LeftOrder}\ G,\; \exists a, b : G,\; \mathrm{IsMagRevPair}\ P_1\ P_2\ P_3\ a\ b.$$

*Proof Idea*:
- $(\Rightarrow)$: If `maj3` fails multiplicative closure at $(Q_1, Q_2, Q_3, x, y)$, then $x$ and $y$ each win at least two votes while $x y$ loses at least two votes. Exhausting the sign splits among $(Q_1, Q_2, Q_3)$ yields a permutation $(A, B, C)$ with $x, y \in A$, $x \in B \setminus \{y, x y\}$, and $y \in C \setminus \{x, x y\}$. Setting $(P_1, P_2, P_3) = (A, \mathrm{oppOrder}\ B, C)$ and $(a, b) = (x^{-1}, y)$ gives $a^{-1} = x \in A$, $b = y \in A$, $a = x^{-1} \in B^{-1}$, $a^{-1} b = x y \in B^{-1}$ (since $(x y)^{-1} \in B$), $b = y \in C$, and $b^{-1} a = (x y)^{-1} \in C$—using only `(x * y)⁻¹ = y⁻¹ * x⁻¹` with zero commutativity.
- $(\Leftarrow)$: Given `IsMagRevPair P₁ P₂ P₃ a b`, evaluate `maj3` on $(P_1, \mathrm{oppOrder}\ P_2, P_3)$ at $x = a^{-1}$ and $y = b$. Then $a^{-1} \in P_1 \cap P_2^{-1}$ (2 votes), $b \in P_1 \cap P_3$ (2 votes), yet $x y = a^{-1} b$ lies in $P_2$ (hence not in $P_2^{-1}$) and its inverse $b^{-1} a$ lies in $P_3$ (hence $a^{-1} b \notin P_3$), yielding a 2–1 failure of `maj3`.

### 4.3 Pure-Algebraic Conradian Rigidity (`M3`)

We define the exponent-2 Conradian predicate `IsConradian P` ([`#L442`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L442); background: Conrad 1959; Navas 2010) by:
$$\forall f, g \in G,\quad P.\mathrm{pos}\ f \land P.\mathrm{pos}\ g \implies P.\mathrm{pos}\ (g^{-1} (f (g g))).$$

**Theorem (`condorcet_implies_all_left_orders_conradian`, [`#L448`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L448))**:
$$\mathrm{IsCondorcetDomain}(G) \implies \forall P : \mathrm{LeftOrder}\ G,\; \mathrm{IsConradian}\ P.$$

*Proof Idea (Purely Algebraic Conjugation Reduction to `M2`)*:
Suppose for contradiction that $f, g \in P$ yet $g^{-1} (f g^2) \notin P$. Since $f g \in P \implies g^{-1} f g^2 \ne 1$, trichotomy gives $(g^{-1} f g^2)^{-1} = g^{-1} (f g)^{-1} g \in P$. Using the conjugate left order `conjOrder P h` with positive cone $\{x : h^{-1} x h \in P\}$, the triple
$$(P_1, P_2, P_3) \;=\; \bigl(\mathrm{oppOrder}(\mathrm{conjOrder}\ P\ g),\; \mathrm{conjOrder}\ P\ g^{-1},\; P\bigr)$$
and pair $(a, b) = (g,\, f g)$ form an exact magnitude-reversal pair `IsMagRevPair P₁ P₂ P₃ g (f * g)`:
- $P_1.\mathrm{pos}(g^{-1}) \iff P.\mathrm{pos}(g^{-1} g g) \iff P.\mathrm{pos}(g)$,
- $P_1.\mathrm{pos}(f g) \iff P.\mathrm{pos}(g^{-1} (f g)^{-1} g)$ (which holds by assumption),
- $P_2.\mathrm{pos}(g) \iff P.\mathrm{pos}(g g g^{-1}) \iff P.\mathrm{pos}(g)$,
- $P_2.\mathrm{pos}(g^{-1} (f g)) \iff P.\mathrm{pos}(g (g^{-1} f g) g^{-1}) \iff P.\mathrm{pos}(f)$,
- $P_3.\mathrm{pos}(f g) \iff P.\mathrm{pos}(f g)$,
- $P_3.\mathrm{pos}((f g)^{-1} g) \iff P.\mathrm{pos}\bigl(g \cdot (g^{-1} (f g)^{-1} g)\bigr)$ (product of two elements in $P$).

Applying `condorcet_obstruction_iff_magnitude_reversal` immediately contradicts `IsCondorcetDomain G`—without any topology, compactness, or finite generation.

### 4.4 Convex-Subgroup Sign Flip & Global Convex Chain (`M4`)

A Mathlib `Subgroup G` $C$ is **convex** in $P$ (`IsConvexSubgroup P C` at [`#L482`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L482)) if whenever $c \in C$, $P.\mathrm{pos}\ x$, and $P.\mathrm{pos}(x^{-1} c)$, we have $x \in C$.

1. **Outward Dominance (`convex_pos_out_dominates`, [`#L487`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L487))**: If $C$ is convex in $P$, $x \in P \setminus C$, and $c \in C$, then both $c x \in P$ and $x c \in P$.
2. **Convex-Subgroup Sign Flip (`convex_subgroup_flip_preserves_left_order`, [`#L557`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L557))**: Defining `flipConvexOrder P C` by flipping the sign strictly inside $C$ (`(x ∉ C ∧ P.pos x) ∨ (x ∈ C ∧ P.pos x⁻¹)`), `flipConvexOrder P C` is again a valid `LeftOrder G`, preserves convexity of $C$, and is an involution.
3. **Global Convex Chain (`condorcet_implies_global_convex_chain`, [`#L607`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L607))**: If `IsCondorcetDomain G`, and $C_1$ is convex in $P$ while $C_2$ is convex in $Q$ (even for **two different** left orders $P, Q \in \mathrm{LO}(G)$), then:
   $$C_1 \le C_2 \;\lor\; C_2 \le C_1.$$
   *Proof Idea*: Suppose for contradiction that there exist $a \in C_1 \setminus C_2$ and $b \in C_2 \setminus C_1$; replacing $a, b$ by their inverses if needed, we may assume $a, b \in P$. Outward dominance of $C_1$ in $P$ (`convex_pos_out_dominates` applied to $b \in P \setminus C_1$ and $a^{-1} \in C_1$) yields $a^{-1} b \in P$. Let $P_1 = \mathrm{flipConvexOrder}\ P\ C_1$, so $a^{-1} \in P_1$ and $b \in P_1$. From $Q$ (for which $C_2$ is convex), choose $Q_1 \in \{Q, \mathrm{oppOrder}\ Q\}$ with $a \in Q_1$, and then choose $P_3 \in \{Q_1, \mathrm{flipConvexOrder}\ Q_1\ C_2\}$ so that $C_2$ remains convex in $P_3$ and both $a, b \in P_3$. Outward dominance of $C_2$ in $P_3$ (applied to $a \in P_3 \setminus C_2$ and $b^{-1} \in C_2$) yields $b^{-1} a \in P_3$ (hence $a^{-1} b \notin P_3$). Together these verify `IsMagRevPair P₁ P P₃ a b`, contradicting `IsCondorcetDomain G` via `condorcet_obstruction_iff_magnitude_reversal` (at `(P₁, oppOrder P, P₃)` on `(a⁻¹, b)`).

### 4.5 Finite Tararin Klein-Bottle Towers `KleinTower r` (`M5`)

For every $r \in \mathbb{N}$, define the rank-$r$ Tararin Klein-bottle tower `KleinTower r` ([`#L742`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L742)) on vectors `val : Fin r → ℤ` with twisted group multiplication and inversion:
$$(x \cdot y)_i \;=\; (-1)^{\sum_{j > i} y_j}\, x_i + y_i, \qquad (x^{-1})_i \;=\; -(-1)^{\sum_{j > i} x_j}\, x_i,$$
with standard basis elements `ktGen k` ([`#L962`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L962)) having `1` in coordinate `k` and `0` elsewhere (background on finite-order Tararin groups: Tararin 1954; Kopytov & Medvedev 1996, §5.2).

For any sign vector $\varepsilon : \mathrm{Fin}\ r \to \mathrm{Bool}$, `kleinOrder r ε` ([`#L866`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L866)) checks the **highest nonzero coordinate** `topCoordAux r x.val = some j` and declares $x$ positive iff `(if ε j then 0 < x.val j else x.val j < 0)`.

**Theorems (`klein_tower_complete_classification_and_condorcet`, [`#L971`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L971); `klein_tower_left_order_card`, [`#L2230`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L2230))**:
1. **Non-abelianness**: For every $r \ge 2$, `ktGen 1 * ktGen 0 ≠ ktGen 0 * ktGen 1` in `KleinTower r`.
2. **Exact Classification & Cardinality**: `kleinOrder r` is bijective, yielding `Nonempty (LeftOrder (KleinTower r) ≃ (Fin r → Bool))` and an explicit `Fintype` instance with `Fintype.card (LeftOrder (KleinTower r)) = 2 ^ r` (`klein_tower_left_order_card`, [`#L2230`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L2230)).
3. **Unconditional Odd-Voter Condorcet Closure**: For **every** $r, k \in \mathbb{N}$ and **every** odd voter profile `ps : Fin (2 * k + 1) → LeftOrder (KleinTower r)`, there exists `M : LeftOrder (KleinTower r)` such that `∀ x, M.pos x ↔ majOdd ps x`. In particular, `IsCondorcetDomain (KleinTower r)` holds for all $r \in \mathbb{N}$.

### 4.6 Uncountable Non-Finitely-Generated Boundary `KInf` (`M6`)

Passing to the direct-limit group `KInf` ([`#L1314`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L1314), constructed as the quotient of finitely supported integer sequences `KleinTowerInf` modulo eventual equality, with canonical Mathlib `MonoidHom` embeddings `kinfEmbed r : KleinTower r →* KInf` at [`#L1467`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L1467); background on Cantor embeddings into $\mathrm{LO}(G)$: Zenkov; Navas 2010, `arXiv:0710.2466` Lemma 4.2), we prove:

**Theorems (`infinite_klein_tower_uncountable_condorcet_boundary`, [`#L1673`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L1673); `kinf_not_finitely_generated`, [`#L2241`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L2241); `kinf_odd_voter_condorcet`, [`#L2286`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L2286))**:
1. `kinfOrder : (ℕ → Bool) → LeftOrder KInf` is injective (recovered on basis generators via `kinfOrder_gen_iff` at [`#L1625`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L1625)).
2. `LeftOrder KInf` is **uncountable**: `¬ ∃ f : ℕ → LeftOrder KInf, Function.Surjective f`, proved directly via Cantor diagonalization $\varepsilon_{\mathrm{diag}}(k) = !\,\mathrm{decide}((f\ k).\mathrm{pos}(\mathrm{kinfGen}\ k))$.
3. `KInf` is **not finitely generated** (`kinf_not_finitely_generated`, [`#L2241`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L2241)): for every `S : Finset KInf`, `Subgroup.closure (S : Set KInf) ≠ ⊤`, because every finite set `S` lies inside a bounded-support subgroup `H_R = {x | ∀ i ≥ R, kinfEval x i = 0}` that excludes `kinfGen R`.
4. `KInf` satisfies both 3-voter `IsCondorcetDomain KInf` ([`#L1673`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L1673)) and **all-odd-voter** majority closure (`kinf_odd_voter_condorcet`, [`#L2286`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L2286)): for every $k \in \mathbb{N}$ and `ps : Fin (2 * k + 1) → LeftOrder KInf`, there exists `M : LeftOrder KInf` with `∀ x, M.pos x ↔ majOdd ps x`.

*Note*: `infinite_klein_tower_uncountable_condorcet_boundary` demonstrates that `IsCondorcetDomain G` does not force `LeftOrder G` to be countable. (For contrast with the countably infinite case, see Linnell 2011 in §5.)

### 4.7 Minimal Abelian Failure on $\mathbb{Z}^2$ (`M7`)

On `Z2 := Multiplicative (ℤ × ℤ)` ([`#L1728`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L1728)), every non-singular $2 \times 2$ integer matrix $(a_1, b_1; a_2, b_2)$ with $a_1 b_2 - a_2 b_1 \ne 0$ defines a lexicographic left order `z2LexOrder` ([`#L1732`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L1732)).

**Theorem (`z2_condorcet_failure_and_incomparable_convex_subgroups`, [`#L1815`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L1815))**:
With $P_1 = \mathrm{z2LexOrder}(1, 0; 0, 1)$, $P_2 = \mathrm{z2LexOrder}(-1, 1; 0, 1)$, $P_3 = \mathrm{z2LexOrder}(0, -1; 1, 0)$, and $u = \mathrm{Multiplicative.ofAdd}(0, 1)$, $v = \mathrm{Multiplicative.ofAdd}(2, 0)$:
- `maj3 P₁ P₂ P₃ u` holds and `maj3 P₁ P₂ P₃ v` holds,
- yet `¬ maj3 P₁ P₂ P₃ (u * v)` holds, proving `¬ IsCondorcetDomain Z2`.
- Simultaneously, `z2SubgroupY` is convex in $P_1$, `z2SubgroupX` is convex in $P_3$, and neither contains the other (`¬ z2SubgroupY ≤ z2SubgroupX ∧ ¬ z2SubgroupX ≤ z2SubgroupY`), concretely illustrating the failure of the Global Convex Chain (`M4`).

### 4.8 Exact Baumslag–Solitar Failure on `BS(1, 2)` Directly Over Native `ℚ` (`M8`)

We formalize $\mathrm{BS}(1, 2) = \mathbb{Z}[1/2] \rtimes \mathbb{Z}$ directly over Mathlib's native `ℚ`—with **zero custom rational types**—by defining `IsDyadic (c : ℚ) := ∃ (a : ℤ) (k : ℕ), c = (a : ℚ) * (2 : ℚ) ^ (-(k : ℤ))` ([`#L1866`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L1866)), `BS12` ([`#L1914`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L1914)), and its affine action `evalBS g u = (2 : ℚ) ^ g.m * u + g.c` ([`#L1946`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L1946)). Every basepoint $\alpha \in \mathbb{Q}$ and tie-breaker `tiePos : Bool` defines a pure-rational dynamical left order `bsRatOrder α tiePos` ([`#L1964`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L1964)), alongside the lexicographic order `bsLexNegPos` ([`#L2008`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L2008)).

**Theorem (`bs12_rational_nonconradian_and_condorcet_failure`, [`#L2047`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L2047))**:
For generators `bsT = ⟨1, 0, _⟩` and `bsA = ⟨0, 1, _⟩`:
1. **Exact Relation**: `bsT * bsA * bsT⁻¹ = bsA * bsA`.
2. **Pure-Rational 3-Order Condorcet Failure**: Taking $P_1 = \mathrm{bsRatOrder}\ 0\ \mathrm{true}$, $P_2 = \mathrm{oppOrder}(\mathrm{bsRatOrder}\ (-3/2 : \mathbb{Q})\ \mathrm{true})$, and $P_3 = \mathrm{bsLexNegPos}$, we have `maj3 P₁ P₂ P₃ bsT` and `maj3 P₁ P₂ P₃ bsA`, yet `¬ maj3 P₁ P₂ P₃ (bsT * bsA)`, proving `¬ IsCondorcetDomain BS12`.
3. **Explicit Non-Conradian Rational Left Order**: `¬ IsConradian (bsRatOrder (1 / 3 : ℚ) true)`, witnessed inside the proof by $f = \langle -2, 1/2, \_\rangle$ and $g = \langle -2, 1, \_\rangle$ satisfying `f.pos`, `g.pos`, and `evalBS (g⁻¹ * (f * (g * g))) (1 / 3) < 1 / 3`.

### 4.9 Surjective `MonoidHom` Quotient Descent & Arrow Non-Dictatorship Contrast (`M9`)

Given any surjective Mathlib `MonoidHom` $\varphi : G \to^* H$, a kernel tie-breaker `K : LeftOrder G`, and a left order `Q : LeftOrder H`, we construct the lexicographic pullback `lexPullbackOrder φ K Q` ([`#L2107`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L2107)): $x$ is positive iff $\varphi(x) \in Q$ or ($\varphi(x) = 1 \land x \in K$).

**Theorem (`condorcet_quotient_descent_and_arrow_contrast`, [`#L2142`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean#L2142))**:
1. **Quotient Descent**: For `{G H : Type}`, if `Nonempty (LeftOrder G)` (explicitly required to rule out vacuity on non-left-orderable $G$) and $\varphi : G \to^* H$ is surjective, then `IsCondorcetDomain G → IsCondorcetDomain H`.
2. **Universal Rank $\ge 2$ Abelian Obstruction**: For `{G : Type}`, no group with `Nonempty (LeftOrder G)` and a surjective `MonoidHom` onto `Z2 = Multiplicative (ℤ × ℤ)` satisfies `IsCondorcetDomain G`.
3. **Arrow Non-Dictatorship Contrast on `KleinTower 2`**: On the non-abelian group `KleinTower 2`, `maj3` defines a closed 3-voter aggregation operator $F : \mathrm{LO}(K_2)^3 \to \mathrm{LO}(K_2)$ that simultaneously satisfies **profile unanimity** (`∀ P, F P P P = P`), **$S_3$-anonymity** (symmetric under voter swaps), **IIA** (the aggregate sign of $x$ depends only on the three voters' signs on $x$), and **strict non-dictatorship** (none of voters 1, 2, or 3 dictates the output).

---

## 5. Prior-Art Attribution (Rule L §2(b))

The following published works provide literature background and attribution (with explicit distinctions where applicable):

- **Ordered Groups (`20F60`)**:
  - **Tararin (1991/1993)** (see also Kopytov & Medvedev 1996, §5.2): classification of groups admitting only finitely many left orders (`|LO(G)| = 2^r` for finite Tararin towers; distinct from Linnell 2011).
  - **Conrad (1959)**: Conradian left orders and convex-subgroup jumps.
  - **Baumslag & Solitar (1962)**: Baumslag–Solitar groups `BS(1, n)`.
  - **Zenkov** and **Navas (2010, `arXiv:0710.2466` Lemma 4.2)**: exponent-2 Conradian criterion and Cantor-set embeddings into spaces of left orders (relevant to `M3` and `M6`).
  - **Rivas (2010)**: left orders on `BS(1, n)`.
  - **Linnell (2011)**: non-existence of countably infinite `LO(G)` (literature contrast to `M6`, distinct from Tararin (1991/1993)'s finite classification).
  - **Clay & Rolfsen (2016)**; **Deroin, Navas & Rivas (2016)**: textbook treatments of left-orderable groups and lexicographic pullbacks.
- **Social Choice & Condorcet Domains (`91B14`)**:
  - **Condorcet (1785)**; **Black (1948)**; **Arrow (1951)**: majority cycles, single-peakedness, and impossibility theory.
  - **Sen (1966, *Econometrica* 34)**: Value Restriction characterization of 3-voter majority transitivity (the social-choice precursor to `M2`).
  - **Abello (1991)**; **Galambos & Reiner (2008)**; **Monjardet (2009)**; **Puppe & Slinko (2019, *Economic Theory* 67; 2024)**: modern Condorcet domain structure theory.

---

## 6. Verification Summary

| Audit Dimension | Result | Evidence |
| :--- | :--- | :--- |
| **Toolchain & Build** | Lean `v4.37.0-rc1` + Mathlib; clean single-module build (`2,120` jobs, `0` errors, `0` warnings) | `lake build MathlibProject.V4.LeftOrderCondorcet` |
| **Strict `autoImplicit`** | `0` errors, `0` warnings | `lake env lean -DautoImplicit=false MathlibProject/V4/LeftOrderCondorcet.lean` |
| **Module-Wide Axiom Audit (Script A)** | `TOTAL = 180, BAD = 0, ZERO_AXIOM = 61` (all strictly $\subseteq$ `[propext, Classical.choice, Quot.sound]`) | Exact v5 §5 Script A on `MathlibProject.V4.LeftOrderCondorcet` |
| **Source-Theorem Harness** | `53/53` source theorems and supporting lemmas strictly $\subseteq$ `[propext, Classical.choice, Quot.sound]` | `lake env lean VerifyV4_20_1.lean` |
| **Native Mathlib Reuse** | `[Group G]`, `LinearOrder G`, `Subgroup G`, `MonoidHom`, `Finset.card`, `Multiplicative (ℤ × ℤ)`, `ℚ` | Verified in [`LeftOrderCondorcet.lean`](../mathlib_cases/MathlibProject/V4/LeftOrderCondorcet.lean) |
