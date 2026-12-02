# Independent Peer-AI Stage-3 Verification & Originality Audit (v4.0) — R13 (Case `20-1`)

- **Case ID / Redo Slot**: `20-1` / `R13` (Odd Track, R&D Window #1)
- **Title**: Condorcet Rigidity of Left-Orderable Groups (`20F60 -> 91B14`)
- **Review Date**: 2026-12-01
- **Reviewed Deliverables**:
  - Lean source: `mathlib_project/MathlibProject/V4/LeftOrderCondorcet.lean` (`2,227` lines)
  - Verification script: `mathlib_project/VerifyV4_20_1.lean` (`67` lines; `50` audited declarations)
  - Deep dive report: `mathlib_project/deep_dives_v4/deep_dive_v4_20_1_left_order_condorcet.md` (`234` lines, patched & byte-synced to `workspace/deep_dives/deep_dive_20_1_left_order_condorcet.md`)
- **Overall Verdict**: **PASS — Tier 1 Verified Flagship Original (ACCEPTED — CONFIRMED ORIGINAL)** *(upgraded from initial `CONDITIONAL PASS` after independent verification of R&D #1's prose patch correcting `-17/24` → `-35/48` on L183 and `flipOrder` → `flipConvexOrder` on L60/L133)*

---

## 1. Gate 1 — Mandatory Items Checklist Verification (`M1–M10`)

Every pre-coding mandatory item (`M1–M10`) from the Stage-1 clearance packet is verified item-by-item against `LeftOrderCondorcet.lean` and `deep_dive_v4_20_1_left_order_condorcet.md`:

| Item | Requirement | Lean Declaration(s) & Exact Lines | Deep-Dive Section | Status |
| :--- | :--- | :--- | :--- | :--- |
| `M1` | Native Mathlib `[Group G]`, `LeftOrder G` with bidirectional Mathlib `LinearOrder G` bridge, `majOdd` via `Finset.card`, and odd-voter majority antisymmetry/trichotomy | `LeftOrder` (`L61`), `LeftOrder.toLinearOrder` (`L105`), `LeftOrder.ofLinearOrder` (`L159`), `left_order_linear_order_bridge` (`L199`), `majOdd` (`L249`), `odd_voter_majority_antisym_trichotomy` (`L270`) | §4.1 | **Complete** |
| `M2` | Exact non-abelian magnitude-reversal obstruction equivalence (`¬ IsCondorcetDomain G ↔ ∃ P₁ P₂ P₃ a b, IsMagRevPair`) with zero commutativity assumptions | `IsMagRevPair` (`L373`), `condorcet_obstruction_iff_magnitude_reversal` (`L381`) | §4.2 | **Complete** |
| `M3` | Pure-algebraic Conradian rigidity (`IsCondorcetDomain G → ∀ P, IsConradian P`) via 3-conjugate witness with zero topology or finite generation | `IsConradian` (`L442`), `condorcet_implies_all_left_orders_conradian` (`L448`) | §4.3 | **Complete** |
| `M4` | Convex-subgroup sign flip preserving `LeftOrder G` and global convex chain (`C₁ ≤ C₂ ∨ C₂ ≤ C₁`) on native Mathlib `Subgroup G` | `IsConvexSubgroup` (`L482`), `convex_pos_out_dominates` (`L487`), `convex_subgroup_flip_preserves_left_order` (`L557`), `condorcet_implies_global_convex_chain` (`L607`) | §4.4 | **Complete** |
| `M5` | Finite Tararin Klein-bottle towers `KleinTower r` (`r : ℕ`): non-abelian for $r \ge 2$, exact bijection `LeftOrder (KleinTower r) ≃ (Fin r → Bool)`, closed under all odd voter counts $2k+1$, `IsCondorcetDomain` | `KleinTower` (`L742`), `kleinOrder` (`L866`), `klein_tower_complete_classification_and_condorcet` (`L971`) | §4.5 | **Complete** |
| `M6` | Uncountable non-finitely-generated boundary `KInf`: injective `(ℕ → Bool) → LeftOrder KInf`, Cantor diagonalization uncountability, `IsCondorcetDomain KInf` | `KInf` (`L1314`), `kinfEmbed` (`L1467`), `kinfOrder` (`L1513`), `infinite_klein_tower_uncountable_condorcet_boundary` (`L1673`) | §4.6 | **Complete** |
| `M7` | Minimal $\mathbb{Z}^2$ (`Z2 = Multiplicative (ℤ × ℤ)`) 3-order Condorcet failure and incomparable convex `Subgroup Z2`s | `Z2` (`L1728`), `z2LexOrder` (`L1732`), `z2_condorcet_failure_and_incomparable_convex_subgroups` (`L1815`) | §4.7 | **Complete** |
| `M8` | Exact `BS12` (`ℤ[1/2] ⋊ ℤ`) directly over native Mathlib `ℚ` (zero `RatQ`): $t a t^{-1} = a^2$, pure-rational 3-order Condorcet failure, and explicit non-Conradian rational order `bsRatOrder (1/3) true` | `IsDyadic` (`L1866`), `BS12` (`L1914`), `evalBS` (`L1946`), `bsRatOrder` (`L1964`), `bs12_rational_nonconradian_and_condorcet_failure` (`L2047`) | §4.8 | **Complete** |
| `M9` | Surjective native Mathlib `MonoidHom` quotient descent, universal rank $\ge 2$ abelian obstruction, and unanimous/anonymous/IIA/non-dictatorial 3-voter aggregation on `KleinTower 2` | `lexPullbackOrder` (`L2107`), `condorcet_quotient_descent_and_arrow_contrast` (`L2142`) | §4.9 | **Complete** |
| `M10` | Clean `MathlibProject/V4/` build, `50/50` `#print axioms` strictly standard, zero dead defs / forbidden tokens / CJK / local path leaks / `route_20` / `Batch 4` / `v4.36`, Puppe–Slinko (2019/2024) cut, 100% English beginner-Lean deep dive & Originality Material Packet | `VerifyV4_20_1.lean` (`L1–L67`), `deep_dive_v4_20_1_left_order_condorcet.md` (`L1–L234`) | §1–§6 | **Complete** |

**Gate 1 Result**: **PASS (`10 / 10 Complete`, zero gaps).**

---

## 2. Gate 2 — Mathematical Correctness, Isolated Build, Axioms, Patch Verification & Hygiene Audit

### 2.1 Independent Isolated Clean Build & Axiom Verification
An independent isolated copy of `mathlib_project/` (excluding `.lake` and `.git`, symlinking `.lake/packages` read-only) was built from scratch in a clean temporary directory under `leanprover/lean4:v4.37.0-rc1`:
- **`lake build MathlibProject.V4.LeftOrderCondorcet`**: `BUILD_EXIT=0` (`5.4s`, `2,120 jobs`, **0 errors, 0 warnings**).
- **`lake env lean VerifyV4_20_1.lean`**: `VERIFY_EXIT=0` (`3.0s`). Every single one of the **50 / 50** audited declarations (all 10 main theorems + 40 supporting lemmas) depends strictly on a subset of `[propext, Classical.choice, Quot.sound]`, including **4 zero-axiom declarations** (`upperParityAux_zero`, `upperSign_sq`, `ktiSign_sq`, `kinf_exists_bound`), with **zero** `sorryAx`, **zero** `Lean.ofReduceBool`, and **zero** custom axioms.

### 2.2 Gate-2 Prose Arithmetic Catch & Re-Verification
During our initial line-by-line prose-vs-Lean audit of `bs12_rational_nonconradian_and_condorcet_failure` (`L2089–L2098`), independent exact rational arithmetic (`fractions.Fraction`) caught an arithmetic error in deep-dive L183:
- For `f = (-2, 1/2)` and `g = (-2, 1)` evaluated at `u = 1/3`, $f(1/3) = 7/12$, $g(1/3) = 13/12$, $g^2(1/3) = 61/48$, $f(g^2(1/3)) = 157/192$, and $(g^{-1} f g^2)(1/3) = 4(157/192) - 4 = \mathbf{-35/48} < 1/3$ (the initial draft wrote `-17/24 = -34/48`), alongside an identifier mismatch `flipOrder` vs. Lean's `flipConvexOrder` on L60/L133.
- An immediate `CONDITIONAL PASS` was issued; R&D #1 patched and byte-synced both `mathlib_project/deep_dives_v4/deep_dive_v4_20_1_left_order_condorcet.md` and `workspace/deep_dives/deep_dive_20_1_left_order_condorcet.md`. Independent re-verification confirmed `0` remaining occurrences of `-17/24` or `flipOrder`, exact presence of `-35/48` and `flipConvexOrder`, and byte-for-byte parity.

### 2.3 Static Hygiene & Direct Theorem-Statement Audit
Automated static scans across `LeftOrderCondorcet.lean` (`2,227` lines), `VerifyV4_20_1.lean` (`67` lines), and `deep_dive_v4_20_1_left_order_condorcet.md` (`234` lines) verified:
- **Forbidden tokens** (`sorry`, `admit`, `native_decide`, custom `axiom`, `unsafe`, `partial def`, `implemented_by`, `extern`, bespoke `RatQ`, `MyGroup`): **0**.
- **Dead definitions**: **0** (`102 / 102` named declarations live).
- **CJK characters**: **0** across all three files.
- **Local absolute path leaks & internal working-file leaks** (`route_20`, `Batch 4`, `v4.36`): **0**.
- Direct inspection of all 10 main theorem signatures (`L199`, `L270`, `L381`, `L448`, `L557`, `L607`, `L971`, `L1673`, `L1815`, `L2047`, `L2142`) confirms complete semantic alignment with the patched deep-dive report and native reuse of Mathlib `[Group G]`, `LinearOrder G`, `Subgroup G`, `MonoidHom`, `Finset.card`, `Multiplicative (ℤ × ℤ)`, and `ℚ`.

**Gate 2 Result**: **PASS (all prose arithmetic, identifier, build, axiom, and hygiene checks verified clean).**

---

## 3. Live 3-Dimensional Originality Audit (Statement, Proof, Formalization)

### 3.1 Verbatim Search Queries & Scope Consulted (2026-12-01)
- **Scope**: Live web search (`search_web`) covering *Economic Theory*, *Bull. London Math. Soc.*, arXiv (`math.GR`, `cs.GT`), ordered-group monographs (Kopytov–Medvedev, Clay–Rolfsen, Deroin–Navas–Rivas), social-choice literature (Puppe–Slinko, Monjardet, Galambos–Reiner), Mathlib4 documentation, and public Lean 4 libraries.
- **Verbatim queries**:
  1. `"Condorcet domain" "left-orderable" OR "left orderable" OR "Conradian" OR "Tararin" OR "Baumslag-Solitar" group`
  2. `"Puppe" "Slinko" "2019" "Condorcet domains, median graphs and the single-crossing property" AND "Linnell" "2011" "left-orderable"`
  3. `"majority" "left orders" OR "left-invariant orders" group "Klein bottle" OR "Conradian" OR "convex subgroup"`
  4. `lean4 mathlib "LeftOrder" OR "Condorcet" OR "Conradian" OR "Tararin" OR "Baumslag" group order`

### 3.2 Closest Prior-Art Matches (Sorted by Relevance)

1. **C. Puppe & A. Slinko — *"Condorcet domains, median graphs and the single-crossing property"* (2019; 2024 survey)**
   - **URL**: `https://link.springer.com/article/10.1007/s00199-017-1089-1` (*Economic Theory* **67**, 2019)
   - **Exact Location**: Characterizations of closed Condorcet domains on finite alternative sets via median graphs, single-crossing structures, and peak-pit domains.
   - **Overlap**: Same social-choice notion of closed Condorcet domains under odd-voter majority voting.
   - **Substantive Difference**: Studies combinatorial Condorcet domains on *finite* alternative sets rather than the space $\mathrm{LO}(G)$ of all left-invariant total orders on an infinite / non-abelian group $G$, and contains none of our group-theoretic rigidity theorems (`M2`–`M9`).

2. **P. A. Linnell (2011) / A. Navas (2010) / V. M. Kopytov & N. Ya. Medvedev (1996) / A. Clay & D. Rolfsen (2016) / B. Deroin, A. Navas, & C. Rivas (2016)**
   - **URL**: `https://doi.org/10.1112/blms/bdq096` (*Bull. London Math. Soc.* **43**(1): 200–202, 2011)
   - **Exact Location**: Tararin groups (`|LO(G)| = 2^r`), Linnell's finite-vs-uncountable dichotomy on `LO(G)`, Conradian left orders, convex-subgroup chains, and dynamical realizations of `BS(1,2)` in $\mathrm{Homeo}_+(\mathbb{R})$.
   - **Overlap**: Provides the classical ordered-group objects (Conradian orders, convex subgroups, Tararin Klein-bottle towers, `BS(1,2)`).
   - **Substantive Difference**: None of these works formulate odd-voter majority aggregation on $\mathrm{LO}(G)$ as a Condorcet domain, nor prove the exact magnitude-reversal equivalence (`M2`), the zero-topology 3-conjugate Conradian rigidity proof (`M3`), global cross-order convex-subgroup comparability (`M4`), the uncountable non-finitely-generated Condorcet boundary `KInf` (`M6`), or quotient descent + Arrow non-dictatorship contrast (`M9`).

3. **Mathlib4 (`Mathlib.Algebra.Order.Group.*`, `Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors`) & External Lean 4 Efforts**
   - **URL**: `https://leanprover-community.github.io/mathlib4_docs/`
   - **Date**: Current (`v4.37.0-rc1`)
   - **Overlap**: Generic ordered-group typeclasses in Mathlib4; web search mentions an external draft effort (`TorteLean`) exploring ordered algebraic structures (`To Be Verified`).
   - **Substantive Difference**: Contains zero formalization of $\mathrm{LO}(G)$ positive-cone spaces, odd-voter Condorcet domains on groups, magnitude-reversal obstructions, Conradian rigidity via 3-voter majority, Tararin Klein-bottle towers `KleinTower r` / `KInf`, or pure-rational `BS(1, 2)` dynamical orders over `ℚ`.

### 3.3 Three-Dimensional Originality Verdict
- **Statement Originality**: **No overlap found within the scope of this search** for: (i) formulating $\mathrm{LO}(G)$ of an infinite/non-abelian left-orderable group as a Condorcet domain; (ii) the exact non-abelian magnitude-reversal obstruction equivalence (`M2`); (iii) pure-algebraic Conradian rigidity without topology or finite generation (`M3`); (iv) cross-order global convex-subgroup chain comparability (`M4`); (v) complete classification & all-odd-voter Condorcet closure of `KleinTower r` (`M5`) and the uncountable non-finitely-generated boundary `KInf` (`M6`); and (vi) pure-rational `BS(1,2)` Condorcet/Conradian failure (`M8`) plus surjective `MonoidHom` quotient descent & Arrow non-dictatorship contrast on `K_2` (`M9`).
- **Proof Originality**: **No overlap found within the scope of this search** for the 6-line 3-conjugate Conradian proof (`(oppOrder (conjOrder P g), conjOrder P g⁻¹, P)` on `(g, f * g)`), the cross-order `flipConvexOrder` chain proof, the direct-limit restriction reduction on `KInf`, and the pure-rational dyadic `BS(1,2)` dynamical witnesses on `ℚ`.
- **Formalization Originality**: **No overlap found within the scope of this search** — first Lean 4 + Mathlib formalization of left-orderable group spaces $\mathrm{LO}(G)$, Conradian rigidity, Tararin towers, `BS(1, 2)` over `ℚ`, and Condorcet domains on groups.

---

## 4. Post-Acceptance Evaluation (Dimensions 3, 4, 5)

- **Dimension 3 — Mathematical Depth & Proof Craft**: **Outstanding (Tier 1)**. The 6-line pure-algebraic 3-conjugate proof of `condorcet_implies_all_left_orders_conradian` (`M3`)—completely bypassing $\mathrm{Homeo}_+(\mathbb{R})$, compactness, and finite generation—is one of the most elegant proofs in the entire v4.0 campaign. Building `BS(1,2)` natively over `ℚ` (`IsDyadic`), `KInf` as a genuine direct limit with Cantor diagonalization, and the bidirectional `LeftOrder G ↔ LinearOrder G` bridge make the formalization both mathematically deep and idiomatic.
- **Dimension 4 — Accessibility & Exposition (Set-Theory + Lean-Beginner Readability)**: **Strong** (now 100% accurate after patching L183 `-35/48` and L60/L133 `flipConvexOrder`). Clear glossary, crisp proof sketches, and transparent prior-art cuts against both `20F60` and `91B14` (including Puppe–Slinko 2019/2024).
- **Dimension 5 — Comparative Standing**: **Tier 1 Verified Flagship Original** — an exceptionally clean, fast-building (`5.4s`, `2,120 jobs`), genuinely novel cross-domain bridge (`20F60 → 91B14`) ranking among the flagship highlights of the v4.0 campaign.
