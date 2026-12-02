# v4.0 Post-Acceptance Comparative Evaluation (All 25 Accepted Cases)

- **Repository Home**: [README.md](../README.md)
- **Completion Date**: `2026-12-01`
- **Audit Scope**: All `25 / 25` accepted `Original Exploration` cases formalized natively on **Lean 4 (`v4.37.0-rc1`) + Mathlib4** across **`94,365` lines of Lean code** and **`1,175` `#print axioms`-audited declarations** (`100%` strictly $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$, `0` errors, `0` warnings, `0 sorry`, `0 native_decide`, `0` dead definitions, `0` unverified prose claims).

---

## 1. Mandatory Acceptance Gates Summary (Must-Pass Prerequisites)

Target Completion (item-by-item `Complete / Partially Complete / Incomplete` against pre-coding mandatory checklists) and Mathematical Correctness (isolated `/tmp` clean build, full `#print axioms` audit on main theorems and supporting lemmas, line-by-line Lean-vs-prose verification, independent Python computational checks, and live citation verification) are strict prerequisite gates. Comparative evaluation is performed strictly after every case passes both mandatory gates.

| Outcome Category | Count | Case Numbers | Verification Evidence |
| :--- | :---: | :--- | :--- |
| **PASS — Tier 1 Verified Flagship Original** | **22** | `06-1`, `08-2`, `81-1`, `52-1`, `60-2`, `60-1`, `94-1`, `91-2`, `62-1`, `20-2`, `37-1`, `54-1`, `20-1`, `93-2`, `16-1`, `51-1`, `18-1`, `93-1`, `47-2`, `39-1`, `57-1`, `39-2` | `100%` mandatory items `Complete`; clean isolated `/tmp` build; `100%` standard axioms; live 3-dimensional originality verified independently in [`reviews/`](../reviews/) |
| **PASS — Tier 2 Verified Scoped Original** | **3** | `65-1`, `51-2`, `55-1` | `100%` mandatory items `Complete`; clean isolated `/tmp` build; `100%` standard axioms; genuine original core cleanly delimited after explicit prior-art cuts (Squier 1988 / A'Campo 1976 / Howlett 1982; Huggan–Huntemann–Stevens 2022 `Nofil`; Swartz 2003 / Chari 1993) |

### Complete Quantitative Inventory of All 25 Accepted v4.0 Modules

| Case | MSC Path | Module (`mathlib_cases/`) | LOC | Audited Axioms | Tier |
| :---: | :--- | :--- | ---: | ---: | :--- |
| **`06-1`** | `06A06/06C05 → 91A06/91A10` | `MathlibProject/V4/SupermodularOrderDim.lean` | `4,175` | `50` | Tier 1 Flagship |
| **`08-2`** | `08B05, 08A40 → 37B10` | `MathlibEven/V4/MalcevSubshifts.lean` | `1,454` | `40` | Tier 1 Flagship |
| **`81-1`** | `81P68 → 51E21` | `MathlibProject/V4/WignerBlockingSets.lean` | `8,970` | `38` | Tier 1 Flagship |
| **`52-1`** | `52B20 → 93B03/93C55` | `MathlibEven/V4/LatticeOrbitMinkowski.lean` | `2,153` | `52` | Tier 1 Flagship |
| **`60-2`** | `60G09 → 91A10` | `MathlibProject/V4/ExchangeableCorrelatedEq.lean` | `2,035` | `41` | Tier 1 Flagship |
| **`60-1`** | `60J10+60E15 → 06A07` | `MathlibEven/V4/EventualStochMonotonePA.lean` | `1,954` | `31` | Tier 1 Flagship |
| **`94-1`** | `94B05 → 06A15/06C10` | `MathlibProject/V4/LocalRepairClosure.lean` | `2,435` | `45` | Tier 1 Flagship |
| **`91-2`** | `91B12 → 68Q45/20M20` | `MathlibEven/V4/TournamentAmendmentDFA.lean` | `1,191` | `29` | Tier 1 Flagship |
| **`62-1`** | `62F03 → 05C69/52B12` | `MathlibProject/V4/MonomialEMergingPolytopes.lean` | `3,107` | `43` | Tier 1 Flagship |
| **`20-2`** | `20N02 → 93A14` | `MathlibEven/V4/KeiGossipConsensus.lean` | `2,871` | `56` | Tier 1 Flagship |
| **`37-1`** | `37E15 → 20F55/15B36` | `MathlibProject/V4/RootSystemZeroEntropy.lean` | `2,844` | `53` | Tier 1 Flagship |
| **`54-1`** | `54A05 → 37B15` | `MathlibEven/V4/CechRegularizationDynamics.lean` | `1,767` | `30` | Tier 1 Flagship |
| **`20-1`** | `20F60 → 91B14` | `MathlibProject/V4/LeftOrderCondorcet.lean` | `2,227` | `50` | Tier 1 Flagship |
| **`65-1`** | `65F10 → 20C08` | `MathlibEven/V4/CartanSorHecke.lean` | `1,808` | `63` | Tier 2 Scoped |
| **`93-2`** | `93B05 → 11B13` | `MathlibProject/V4/BinaryKrylovHorizon.lean` | `2,862` | `29` | Tier 1 Flagship |
| **`16-1`** | `16L60 → 68Q70` | `MathlibEven/V4/FrobeniusWfaDefect.lean` | `3,556` | `64` | Tier 1 Flagship |
| **`51-1`** | `51E12 → 06A15` | `MathlibProject/V4/GQConceptLattice.lean` | `8,665` | `49` | Tier 1 Flagship |
| **`18-1`** | `18A40 → 91A05` | `MathlibEven/V4/MinimaxEulerAdjunction.lean` | `2,911` | `46` | Tier 1 Flagship |
| **`93-1`** | `93B27 → 06C10` | `MathlibProject/V4/ControlledInvariantLattice.lean` | `12,682` | `34` | Tier 1 Flagship |
| **`51-2`** | `51E21 → 91A46` | `MathlibEven/V4/CompleteArcGame.lean` | `3,159` | `73` | Tier 2 Scoped |
| **`55-1`** | `55U10/55U15 → 05B35/94A62` | `MathlibProject/V4/MatroidPortHomology.lean` | `7,693` | `35` | Tier 2 Scoped |
| **`39-1`** | `39B82 → 91B06` | `MathlibEven/V4/SincovStabilityChordal.lean` | `2,422` | `41` | Tier 1 Flagship |
| **`57-1`** | `57M15 → 05C10/90C27` | `MathlibEven/V4/RibbonPartialDualLandscape.lean` | `5,335` | `106` | Tier 1 Flagship |
| **`47-2`** | `47L35 → 06A07/05C70` | `MathlibEven/V4/CSLHyperreflexivity.lean` | `4,489` | `47` | Tier 1 Flagship |
| **`39-2`** | `39B12 → 20M20` | `MathlibProject/V4/MonotoneIterativeRoots.lean` | `1,600` | `30` | Tier 1 Flagship |
| **Total** | **25 Accepted Cases** | **12 `MathlibProject/V4` + 13 `MathlibEven/V4`** | **`94,365`** | **`1,175`** | **22 Tier 1 · 3 Tier 2** |

---

## 2. Post-Acceptance Cross-Case Comparative Analysis (Ties Explicitly Allowed)

### 2.1 Dimension 1 — Proof Methods & Mathematical Insight

Across all 25 accepted cases, four distinct proof-insight archetypes emerge; within the top tier, multiple cases **tie** because their mathematical contributions excel along complementary axes:

1. **Invariant Discovery & Structural Equivalence Class (Co-Leaders — Tie: `93-1`, `51-1`, `47-2`, `39-1`)**:
   - **`93-1` (`ControlledInvariantLattice.lean`)**: Identifies monic irreducible polynomials $p \in K[X]$ ($2 \le \deg p \le r$) as the exact arithmetic obstruction governing gradedness and upper semimodularity of $\mathcal{I}(A, B)$ across every `[Field K]`, bridging geometric control (`93B27`) to `IncidenceAlgebra.mu ℤ` (`06C10`) with two universal finite-field Möbius laws (`(-1)^n q^{C(n,2)-1}(q-1)` at $r=1$ and dimension-independent `q - 1` at $m=1$).
   - **`51-1` (`GQConceptLattice.lean`)**: Discovers the exact integer exterior span-covering defect $|E(x, y)| = t(s - t)(s - 1)$ as both an elementary proof of Payne–Thas ($s = 1 \lor t \le s$) and the exact five-way obstruction to modularity/semimodularity on `Mathlib.Order.Concept`, then separates cospectral $\mathrm{SRG}(40, 12, 2, 4)$ twins $W(3)$ vs. $Q(4, 3)$ algebraically (Plücker + $3 \times 3$ Gram determinant + constructive second center) without brute force.
   - **`47-2` (`CSLHyperreflexivity.lean`)**: Proves lossless biclique-to-order-ideal collapse (`dim2Star_eq_fractionalBicliqueCover`) and builds zero-solver strong LP minimax duality directly from Mathlib's `geometric_hahn_banach_point_closed`, revealing the Nest–Diagonal norm inversion reversing Arveson's $\ell^2 \to \ell^2$ hierarchy and an unbounded Sperner integrality gap via `IsAntichain.sperner`.
   - **`39-1` (`SincovStabilityChordal.lean`)**: Pairs constructive Bellman–Ford potential duality over arbitrary ordered fields with a universal staircase cycle witness (`1 - 2/c(G)`) and pure linear-algebraic $H^1(\mathrm{Cl}(G); F) = 0$ finiteness (`Submodule.exists_isCompl` + `LinearMap.exists_leftInverse_of_injective`), yielding an exact four-regime phase diagram (`< 1` chordal, `= 1` critical, `3/2` super-unity $\mathrm{Disk}_6$, `∞` $H^1 \neq 0$).
   - *Basis for tie*: `93-1` and `51-1` lead on algebraic-combinatorial classification depth across infinite families of lattices and finite geometries, while `47-2` and `39-1` lead on functional-analytic / cohomological duality machinery.

2. **Compact Reusable Abstraction & Short-Proof Elegance (Co-Leaders — Tie: `18-1`, `20-1`, `08-2`, `39-2`, `37-1`)**:
   - **`18-1` (`MinimaxEulerAdjunction.lean`)**: Proves unconditional $(4n+1) \times 2n$ Goldman–Tucker strong LP duality over every ordered field and lifts adjunctions (`CategoryTheory.Adjunction`) to $\{0,1\}$-row-stochastic intertwining $P_F Z_{\mathcal{D}} = Z_{\mathcal{C}} P_G^{\mathsf{T}}$, yielding the directed southeast obstruction and singular-category survival (`catSing`) beyond Leinster (2008).
   - **`20-1` (`LeftOrderCondorcet.lean`)**: Delivers a 6-line pure group-algebraic proof of Conradian rigidity (`IsCondorcetDomain(G) ⇒ ∀P, IsConradian(P)`) without topology or finite generation, complemented by all-rank `KleinTower r` odd-majority closure and native `ℚ` `BS(1,2)` separation.
   - **`08-2` (`MalcevSubshifts.lean`)**: Replaces compactness arguments with finite `Finset.card` stabilization to prove every 1D Mal'cev subshift is automatically SFT with dense periodic points, with 7 pure zero-axiom theorems.
   - **`39-2` (`MonotoneIterativeRoots.lean`)**: Achieves maximal theorem-to-LOC density (`1,600` LOC) via the discrete 1-Lipschitz Abel height hierarchy, bottleneck level-pigeonhole bound, explicit 5-piece root `piecewiseRootTs`, and `GaloisConnection` vs. `OrderDual` separation.
   - **`37-1` (`RootSystemZeroEntropy.lean`)**: Proves an arbitrary-rank $\mathrm{GL}_r(\mathbb{Z})$ zero-entropy rigidity iff theorem via condensation DAG top-peeling alongside native `Matrix.charpoly` verification of all 8 polynomials.

3. **Extremal Constructions & Landscape Obstructions (Co-Leaders — Tie: `57-1`, `16-1`, `20-2`, `52-1`, `93-2`, `94-1`, `06-1`, `62-1`)**:
   - **`57-1` (`RibbonPartialDualLandscape.lean`)**: Solves all $2^{2k}$ partial duals of $K_{2,k}$ in closed form, hits the exact complement-symmetry escape-radius ceiling $\rho(G_r) = |E|/2$, proves exact 1-sum genus additivity, and refutes valuated $\Delta$-matroid / jump M-convexity in both signs (`+γ` and `-γ`).
   - **`16-1` (`FrobeniusWfaDefect.lean`)**: Establishes constructive `[CommRing K]` Nakayama–WFA transition intertwining $M_a N^\top = N^\top M_{\nu(a)}$, characteristic-free $\delta_{\min}(T_n(K)) = \lfloor n^2/4\rfloor$, and an exact field-size phase transition (`|K| ≥ 3` vs. `ZMod 2`: `12` vs. `13`) on $I(K_{3,1,3}, K)$.
   - **`20-2`**, **`52-1`**, **`93-2`**, **`94-1`**, **`06-1`**, **`62-1`** each pair universal infinite-family theorems with sharp boundary witnesses.

4. **Illuminating Finite Classification & Certified Enumeration (Co-Leaders: `81-1`, `55-1`, `93-1`, `51-2`, `93-2`)**:
   - Certified pure-kernel classification (zero `native_decide`) provides genuine structural insight by pinpointing which extremal configurations decide the theorem:
     - **`81-1`**: Exhaustive `AG(2,5)` 9-point orbit classification + exact $\mathbb{Z}[\zeta_5]$ SOS certificates prove $10 \le \beta_Q(5) \le 13$ vs. classical $\beta_W(5) = 9$.
     - **`55-1`**: Exhaustive Dedekind-4 traversal (`168` monotone / `114` connected / `20` $S_4$-orbits) exposes the exact 16-vs-4 split matching Seymour's forbidden minors $\Phi, \Psi_3, C_\Phi, C_\Phi^*$.
     - **`93-1`**: Certified `ZMod 2` Brunovsky census isolates `(2, 2)` vs. `(3, 1)` at `(n, m, r) = (4, 2, 2)` as the minimal 4-invariant split.
     - **`51-2`**: Collapses `PG(2,5)` 5-arcs via `PGL(3,5)` 4-frame normalization to 6 Segre-conic cases and partitions all 13 `AG(2,5)` Move-4 plays into 3 parallelograms + 4 elliptic quadrangles vs. 6 smooth-parabola trapezoids.

### 2.2 Dimension 2 — English Documentation Readability (Readers: Basic Set Theory + Lean Beginners)

- **All `25 / 25` Deep Dives Meet Full v4.0 Baseline**: `100%` English, verified `#L` anchors to exact Lean declarations, mandatory 1-to-1 checklist-to-Lean tables, explicit `[Lean-Verified]` / `[Cited-Verified]` / `[Python-Verified]` provenance tags, and explicit prior-art cuts.
- **Standout Co-Leaders (Tie: `18-1`, `51-2`, `47-2`, `39-1`, `51-1`, `93-1`, `55-1`, `39-2`)**:
  - `MathlibEven/V4` reports (`18-1`, `51-2`, `47-2`, `39-1`, `57-1`, `16-1`, `65-1`) stand out for uniform 4-column Set-Theory $\leftrightarrow$ Literature $\leftrightarrow$ Mathlib4 beginner glossaries, explicit Open-Frontier sections, and transparent axiom-footprint notes.
  - `MathlibProject/V4` reports (`51-1`, `93-1`, `55-1`, `39-2`, `93-2`, `20-1`) stand out for quantitative local Mathlib4 overlap audit tables, explicit grading/convention warnings for Lean newcomers, and high-density `#L` anchor maps (`73–112` exact anchors).

### 2.3 Dimension 3 — Source-Backed Original Contribution

- **Tier 1 Verified Flagship Originals (`22 / 25`)**: Independent live web, arXiv, DOI, and Mathlib4 audits recorded zero statement, proof, or formalization overlap on flagship claims while transparently citing classical foundations (full verbatim query logs in [`reviews/`](../reviews/)).
- **Tier 2 Verified Scoped Originals (`3 / 25`: `65-1`, `51-2`, `55-1`)**: Strictly scoped around established prior art (Squier 1988 / A'Campo 1976 / Howlett 1982; Huggan–Huntemann–Stevens 2022 `Nofil`; Swartz 2003 / Chari 1993) with clearly delineated, machine-verified original cores.
