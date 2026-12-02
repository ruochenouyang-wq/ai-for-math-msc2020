# Independent Peer-AI Stage-3 Verification & Originality Audit (v4.0) — R10 (Case `20-2`)

- **Case ID / Redo Slot**: `20-2` / `R10` (Even Track, R&D Window #2)
- **Title**: Synchronous Pairwise Gossip Consensus on Involutory Quandles (Keis): Cubing Laws, 3-Group Dichotomies, and the Matching-Number Phase Transition (`20N02 -> 93A14`)
- **Review Date**: 2026-12-01
- **Reviewed Deliverables**:
  - Lean source: `mathlib_project_rd2/MathlibEven/V4/KeiGossipConsensus.lean` (`2,871` lines)
  - Verification script: `mathlib_project_rd2/VerifyV4_20_2.lean` (`89` lines; `56` audited declarations)
  - Deep dive report: `mathlib_project_rd2/deep_dives_v4/deep_dive_v4_20_2_kei_gossip_consensus.md` (`256` lines)
- **Overall Verdict**: **PASS — Tier 1 Verified Flagship Original (ACCEPTED — CONFIRMED ORIGINAL)**

---

## 1. Gate 1 — Mandatory Items Checklist Verification (`M1–M10`)

Every pre-coding mandatory item (`M1–M10`) from the Stage-1 clearance packet is verified item-by-item against `KeiGossipConsensus.lean` and `deep_dive_v4_20_2_kei_gossip_consensus.md`:

| Item | Requirement | Lean Declaration(s) & Exact Lines | Deep-Dive Section | Status |
| :--- | :--- | :--- | :--- | :--- |
| `M1` | Native Mathlib `Quandle`-based `Kei` (`Quandle.Dihedral n` instance), `Ψ`-equivariance, adjoint displacement cubing `(act' x * act' y)^(3^k)` / `(act' y * act' x)^(3^k)`, faithful `k`-step iff, `ShelfHom` functoriality | `Kei` (`L69`), `Quandle.Dihedral` instance (`L76`), `shelfHom_reachesConsensus` (`L166`), `kei_displacement_cubing_law` (`L191`) | §2, §4.1 | **Complete** |
| `M2` | Arbitrary Mathlib `[Group G]` on `Core G`: exact displacement `x_k⁻¹ y_k = (x⁻¹ y)^((-3)^k)`, `k`-step iff, global exponent dividing `3^k`, universal 3-torsion-free zero-collapse iff, abelian `Ψ`-injectivity iff 3-torsion-free | `Core` (`L267`), `core_k_step_disp` (`L293`), `core_k_step_eq_iff` (`L311`), `core_group_cubing_and_three_group_dichotomy` (`L334`) | §4.2 | **Complete** |
| `M3` | Exponent-3 three-node `P_3`/`K_3` basin `s 2 = s 1 ◃ s 0`, exact `N^2` cardinality via `Fintype.card`, strict 6-cycle trap with `Nodup` on `P_3` | `exp3_k3_invariant` (`L473`), `exp3_three_node_six_cycle_trap` (`L567`) | §4.3 | **Complete** |
| `M4` | Star graph `K_{1, n-1}` (`n ≥ 4`): `StarTrapped` invariant, exact 1-step horizon iff, exact basin cardinality `N * (1 + (n - 1) * (N - 1))` | `starGraph` (`L674`), `StarTrapped` (`L681`), `star_graph_one_step_horizon` (`L744`) | §4.4 | **Complete** |
| `M5` | Universal `∏ w, φ (s w)` conservation via Mathlib `MonoidHom`, `3 ∣ n` obstruction on all graphs, surjective fiber bound `|A| * |Basin| ≤ |G|^n` | `abel_exp3_reachable_conserved` (`L1009`), `abelianization_mod3_sum_conservation` (`L1025`) | §4.5 | **Complete** |
| `M6` | Constructive universal global consensus on `R_3` for ALL `n ≥ 4, n % 3 ≠ 0`, connected `SimpleGraph (Fin n)` with `ν(Γ) ≥ 2`, plus sharp `n = 4` (`21/81` vs 5 `ν ≥ 2` graphs), `n = 5` (`27/243` vs `P_5`), `n = 6` (`K_6` obstruction) | `connected_matching_two_has_P4` (`L1173`), `p4Solve_sound` (`L1375`), `p4Drive_sound` (`L1379`), `freeze_outside_p4` (`L1710`), `r3_matching_two_global_consensus` (`L2051`) | §5 | **Complete** |
| `M7` | Non-abelian `Heis3` over `ZMod 3` (order 27, exponent 3): surjective `heisAbHom`, 1-step collapse, `P_3/K_3` basin `729/2187`, central `(1, 1, z)` proving `M5` non-sufficiency, `K_{1,3}` basin `2133`, `(1, a, b, 1)` & `(1, 1, 1, z)` trapped on `K_{1,3}` yet solving on `P_4` in 3 and 6 steps | `Heis3` (`L2141`), `heisAbHom` (`L2199`), `heisenberg_f3_nonabelian_witness` (`L2220`) | §6.1 | **Complete** |
| `M8` | Bijective `coreZModToDihedral`, four-regime dihedral spectrum `R_3`, `R_9`, `R_5`, `R_6` (`18/36`), and `R_9 → R_3` pullback trapping `(0,0,0,1)` on `K_{1,3}` while solving on `P_4` in 8 explicit steps | `coreZModToDihedral_bijective` (`L2314`), `r9ToR3` (`L2324`), `dihedral_kei_r3_r5_r9_r6_spectrum` (`L2337`) | §6.2 | **Complete** |
| `M9a–d` | Faithfulness (`R_4`) & involutivity (`Quandle.Conj Heis3`, `S4ThreeCycle`) boundaries + non-kei 1-step Alexander quandle `Alex5` degeneration (`P_3`: `45/125`; `P_4`: `485/625`, `140` trapped across 7 affine orbits, witness `(0,0,0,1)`) | `S4ThreeCycle` (`L2434`), `faithfulness_and_involutivity_failure_boundaries` (`L2486`), `Alex5` (`L2556`), `non_kei_alexander_mod5_degeneration` (`L2823`) | §6.3, §6.4 | **Complete** |
| `M10` | Clean native Mathlib4 build, `#print axioms` on all main + supporting declarations strictly standard, zero dead defs / forbidden tokens / CJK / local path leaks, 100% English beginner-accessible deep dive with explicit "Chameleons of Three Colors" cut + verified literature + Originality Input Packet | `VerifyV4_20_2.lean` (`L1–L89`), `deep_dive_v4_20_2_kei_gossip_consensus.md` (`L1–L256`) | §1–§8 | **Complete** |

**Gate 1 Result**: **PASS (`10 / 10 Complete`, zero gaps).**

---

## 2. Gate 2 — Mathematical Correctness, Isolated Build, Axioms & Hygiene Audit

### 2.1 Independent Isolated Clean Build & Axiom Verification
An independent isolated copy of `mathlib_project_rd2/` (excluding `.lake` and `.git`, symlinking `.lake/packages` read-only) was built from scratch in a clean temporary directory under `leanprover/lean4:v4.37.0-rc1`:
- **`lake build MathlibEven.V4.KeiGossipConsensus`**: `BUILD_EXIT=0` (`7.8s`, `2,580 jobs`, **0 errors, 0 warnings**).
- **`lake env lean VerifyV4_20_2.lean`**: `VERIFY_EXIT=0` (`3.0s`). Every single one of the **56 / 56** audited declarations (all 10 main theorems + 46 supporting lemmas) depends strictly on a subset of `[propext, Classical.choice, Quot.sound]`, including **2 zero-axiom declarations** (`reachable_of_applyEdges`, `alex5P4_trapped_not_mono`), with **zero** `sorryAx`, **zero** `Lean.ofReduceBool`, and **zero** custom axioms.

### 2.2 Static Hygiene & Anchor Audit
Automated static scans across `KeiGossipConsensus.lean` (`2,871` lines), `VerifyV4_20_2.lean` (`89` lines), and `deep_dive_v4_20_2_kei_gossip_consensus.md` (`256` lines) verified:
- **Forbidden tokens** (`sorry`, `admit`, `native_decide`, custom `axiom`, `unsafe`, `partial def`, `implemented_by`, `extern`): **0**.
- **Dead definitions**: **0** (`155` named declarations; zero dead `def`/`abbrev`/`structure`).
- **CJK characters**: **0** across all three files.
- **Local absolute path leaks**: **0** across all three files.
- **Internal working-file leaks**: **0**.
- **Line-anchor audit**: All `66 / 66` line references in `deep_dive_v4_20_2_kei_gossip_consensus.md` match the exact declaration lines in `KeiGossipConsensus.lean`.

### 2.3 Direct Audit of Mathematical Definitions, Quantifiers & Prose-vs-Lean Consistency
Direct inspection of all 10 main theorem statements (`L191`, `L334`, `L567`, `L744`, `L1025`, `L2051`, `L2220`, `L2337`, `L2486`, `L2823`) and core definitions (`L69–L114`) confirms 100% alignment between prose and Lean:
- `Kei` (`L69`) natively extends Mathlib's `Quandle` (left-acting `x ◃ y`), registers `Quandle.Dihedral n` directly via `Quandle.dihedralAct.inv n` (`L76`), and uses Mathlib's `Rack.act'`, `Rack.ad_conj`, `Rack.IsInvolutory`, `Quandle.Conj`, `ShelfHom`, and `SimpleGraph (Fin n)`.
- Every quantitative basin count claimed in the report (`N^2`, `N(1+(n-1)(N-1))`, `21/81`, `27/243`, `729/2187`, `2133`, `18/36`, `45/125`, `485/625`) is **kernel-verified directly in Lean** (`Fintype.card`) with zero unproved `[Python-Verified]` gaps!
- The universal $R_3$ consensus theorem (`r3_matching_two_global_consensus`, `L2051`) genuinely quantifies over *all* `n : ℕ` with `4 ≤ n` and `n % 3 ≠ 0`, *all* connected `Γ : SimpleGraph (Fin n)` with `HasMatchingTwo Γ`, and *all* initial states `s : Fin n → R3`, with a fully constructive five-stage proof (shortest-walk $P_4$ extraction, kernel-decided $P_4$ driver/solver, disagreement pulling, maximum-distance inductive vertex freezing, and conserved mod-3 sum closure).
- In `non_kei_alexander_mod5_degeneration` (`L2823`), the proof avoids brute-force exhaustion over $625$ states by normalizing modulo the affine automorphism group $\mathrm{Aff}(\mathbb{Z}/5\mathbb{Z})$ into 7 closed trapped orbits (140 states) and 24 explicitly solved orbits (485 states), verified cleanly via `Fintype.card_congr` and kernel `decide`.

**Gate 2 Result**: **PASS (zero mathematical, formalization, axiom, anchor, or hygiene defects).**

---

## 3. Live 3-Dimensional Originality Audit (Statement, Proof, Formalization)

### 3.1 Verbatim Search Queries & Scope Consulted (2026-12-01)
- **Scope**: Live web search (`search_web`) covering arXiv, *Tohoku Math. J.*, *Math. Z.*, *IEEE Trans. Inf. Theory*, *J. Pure Appl. Algebra*, recreational mathematics ("Chameleons of Three Colors" / *Kvant* / Tournament of Towns), Mathlib4 documentation (`Mathlib.Algebra.Quandle`), and public Lean 4 repositories.
- **Verbatim queries**:
  1. `"chameleons" "three colors" graph OR "matching" OR "star" OR "connected" OR "non-complete" consensus`
  2. `"quandle" OR "kei" "gossip" OR "consensus" "graph" OR "pairwise" OR "cubing"`
  3. `"Takasaki" "1943" OR "1942" "kei" "Tohoku" AND "Fischer" "1964" "Distributive Quasigruppen"`
  4. `"chameleons" "graph" "coloring" OR "recoloring" "third color" OR "three colors" arxiv`
  5. `lean4 mathlib "Quandle" "gossip" OR "consensus" OR "kei" OR "Dihedral"`
  6. `"Boyd" "Ghosh" "Prabhakar" "Shah" "2006" "Randomized Gossip Algorithms" "IEEE"`

### 3.2 Closest Prior-Art Matches (Sorted by Relevance)

1. **"Chameleons of Three Colors" Problem (*Kvant* / Tournament of Towns)**
   - **URL**: `https://www.cut-the-knot.org/Curriculum/Algebra/Chameleons.shtml` (canonical exposition)
   - **Date**: Classical Olympiad folklore (late 20th century)
   - **Exact Location**: Classic three-color pairwise meeting problem (`(13, 15, 17)` chameleons) and its mod-3 pairwise difference invariant.
   - **Overlap**: Coincides with the exact special case $Q = R_3 = \mathrm{Core}(\mathbb{Z}/3\mathbb{Z})$ on the complete graph $K_n$, where the mod-3 sum invariant blocks consensus when $3 \mid n$ and the sum is nonzero.
   - **Substantive Difference**: Operates only on the 3-element abelian group $\mathbb{Z}/3\mathbb{Z}$ over complete graphs $K_n$. It contains none of: (i) the general kei adjoint cubing law $(S_x S_y)^{3^k}$ (`M1`) or non-abelian core-group 3-group dichotomy (`M2`); (ii) the non-abelian $\mathrm{Heis}_3(\mathbb{F}_3)$ analysis showing abelianization is strictly necessary but not sufficient (`M7`); (iii) the star one-step horizon $N(1+(n-1)(N-1))$ (`M4`) or the universal matching-number $\nu(\Gamma) \ge 2$ global consensus theorem on arbitrary connected graphs (`M6`); or (iv) the dihedral spectrum (`M8`) and non-kei `Alex5` degeneration (`M9d`).

2. **Boyd, Ghosh, Prabhakar & Shah — *"Randomized Gossip Algorithms"***
   - **URL**: `https://web.stanford.edu/~boyd/papers/pdf/gossip_ieee_tit.pdf`
   - **Date**: 2006 (*IEEE Trans. Inf. Theory* **52**(6): 2508–2530)
   - **Exact Location**: Sections I–III (pairwise averaging gossip on undirected graphs, convergence rate governed by second-largest eigenvalue of doubly stochastic matrices).
   - **Overlap**: Same network-level distributed pairwise gossip paradigm along edges of an undirected graph $\Gamma$.
   - **Substantive Difference**: Studies linear real-valued averaging, where every connected graph achieves global consensus and topology affects only mixing rate; our work studies discrete non-linear involutory quandle reflections, revealing sharp algebraic (3-group / exponent-3) and topological ($\nu(\Gamma) = 1$ vs. $\nu(\Gamma) \ge 2$) reachability phase transitions.

3. **Takasaki (1942/1943) & Fischer (1964) — Foundational Kei & Distributive Quasigroup Theory**
   - **URL**: `https://en.wikipedia.org/wiki/Racks_and_quandles` (bibliographic record for Takasaki, *Tohoku Math. J.* **49**: 145–207, 1942/1943; Fischer, *Math. Z.* **83**: 267–303, 1964)
   - **Date**: 1942/1943; 1964
   - **Exact Location**: Definition of keis / core reflections (Takasaki) and solvability / 3-group structure of multiplication groups of finite distributive quasigroups (Fischer). *[Historical papers verified via metadata/summaries; `To Be Verified` against full German/Japanese original texts for any incidental pairwise iteration remark.]*
   - **Overlap**: Introduces keis, core reflections $y x^{-1} y$, and highlights the algebraic prominence of the prime $3$ in self-distributive systems.
   - **Substantive Difference**: Neither paper formulates synchronous pairwise gossip dynamics $\Psi(x, y) = (y \triangleleft x, x \triangleleft y)$ on graphs, the $3^k$ displacement cubing law, star horizons, or the $\nu(\Gamma) \ge 2$ consensus phase transition.

4. **Morris (2006) & Oliveira (2013) — *"The Chameleon Process"* (Exclusion/Interchange Mixing on Graphs)**
   - **URL**: `https://arxiv.org/abs/1811.10537` / `https://arxiv.org/abs/1007.2669`
   - **Date**: 2006–2019
   - **Exact Location**: Auxiliary randomized color-changing process (red/white/pink/black particles) for bounding mixing times of exclusion processes on graphs.
   - **Overlap**: Shares only the "chameleon" name and graph-local pairwise color updates.
   - **Substantive Difference**: Completely unrelated probabilistic coupling tool; does not use quandles, keis, core reflections, or deterministic reachability basins.

5. **Mathlib4 (`Mathlib.Algebra.Quandle`)**
   - **URL**: `https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Quandle.html`
   - **Date**: Current (`v4.37.0-rc1`)
   - **Exact Location**: `Shelf`, `Rack`, `Quandle`, `Rack.IsInvolutory`, `Quandle.Conj`, `Quandle.Dihedral`, `ShelfHom`.
   - **Overlap**: Provides the foundational rack/quandle definitions consumed natively by `KeiGossipConsensus.lean`.
   - **Substantive Difference**: Contains zero formalization of synchronous pairwise gossip dynamics, displacement cubing, core-group 3-group dichotomies, star horizons, or graph consensus phase transitions.

### 3.3 Three-Dimensional Originality Verdict
- **Statement Originality**: **No overlap found within the scope of this search** for: (i) the universal kei adjoint displacement cubing law (`kei_displacement_cubing_law`) and arbitrary-group core cubing / 3-torsion-free dichotomy (`core_group_cubing_and_three_group_dichotomy`); (ii) the star one-step horizon exact basin $N(1+(n-1)(N-1))$ (`star_graph_one_step_horizon`) and exponent-3 6-cycle trap (`exp3_three_node_six_cycle_trap`); (iii) the universal matching-number $\nu(\Gamma) \ge 2$ global consensus phase transition on $R_3$ for all $n \ge 4$, $3 \nmid n$ (`r3_matching_two_global_consensus`); and (iv) the sharp non-abelian (`Heis3`), dihedral-spectrum (`R_3, R_9, R_5, R_6`), and non-kei Alexander (`Alex5`: $485/625$ on $P_4$) boundary hierarchy.
- **Proof Originality**: **No overlap found within the scope of this search** for the constructive five-stage $\nu(\Gamma) \ge 2$ consensus algorithm (shortest-walk $P_4$ extraction, non-monochromatic $P_4$ driver, disagreement pulling, maximum-distance inductive vertex freezing preserving active connectivity, and conserved mod-3 sum closure) and the $\mathrm{Aff}(\mathbb{Z}/5\mathbb{Z})$ orbit-normalized degeneration proof on `Alex5`.
- **Formalization Originality**: **No overlap found within the scope of this search** — first Lean 4 + Mathlib formalization building distributed kei gossip dynamics natively atop `Mathlib.Algebra.Quandle` and `Mathlib.Combinatorics.SimpleGraph.Basic`.

---

## 4. Post-Acceptance Evaluation (Dimensions 3, 4, 5)

- **Dimension 3 — Mathematical Depth & Proof Craft**: **Outstanding (Tier 1)**. The case bridges knot-theoretic / universal algebra (`20N02`) and distributed network dynamics (`93A14`) with remarkable elegance. The one-line `kei_one_step_cubing` identity using `Rack.ad_conj` + involutivity is crystalline; the general `r3_global_consensus_of_matching_two` proof for all `n ≥ 4, 3 ∤ n` and all connected `ν(Γ) ≥ 2` graphs is a genuine graph-algorithmic tour de force; and every single boundary hypothesis (faithfulness, involutivity, abelianness, matching number, divisibility by 3) is pinpointed by a sharp, kernel-verified counterexample (`R_4`, `Quandle.Conj Heis3`, `S4ThreeCycle`, `Alex5`, `Heis3`, `K_{1, n-1}`, `K_6`).
- **Dimension 4 — Accessibility & Exposition (Set-Theory + Lean-Beginner Readability)**: **Exemplary**. Section 2 walks a set-theory / Lean-beginner reader gently through `Group`, `Multiplicative (ZMod m)`, `SimpleGraph`, `Shelf`/`Rack`/`Quandle`/`Kei`, `Core G`, `Heis3`, and `Alex5`; the "Chameleons of Three Colors" cut in §7.1 is honest, transparent, and razor-sharp; and all 66 line references match the Lean file exactly.
- **Dimension 5 — Comparative Standing**: **Tier 1 Verified Flagship Original** — among the very top cases accepted in the v4.0 campaign (standing alongside `R01 (06-1)`, `R02 (08-2)`, `R06 (60-1)`, `R07 (94-1)`, and `R08 (91-2)`), distinguished by having 100% of its quantitative counts and graph algorithms verified directly in the Lean kernel with zero external computational gaps.
