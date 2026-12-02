# Independent Peer-AI v4.0 Review — Case `52-1` (`R04`): Lattice Polytope Orbit Minkowski Sums, Parabolic Shear Hole Counts & Elliptic Permanent-Hole Obstructions

- **Campaign & Standard**: 27-Case v4.0 Redo Campaign (`R04`, Case `52-1`, Even Track / R&D Window #2)
- **MSC2020 Bridge**: `52B20 → 93B03 / 93C55` (Lattice Polytopes in Convex & Discrete Geometry → Attainable Sets & Discrete-Time Linear Control Systems)
- **Reviewed Artifacts**:
  - `mathlib_project_rd2/MathlibEven/V4/LatticeOrbitMinkowski.lean` (`2,153` LOC, Lean `v4.37.0-rc1` + Mathlib `v4.37.0-rc1`)
  - `mathlib_project_rd2/VerifyV4_52_1.lean` (`76` LOC, `#print axioms` audit of `52` main theorems & supporting key lemmas)
  - `mathlib_project_rd2/deep_dives_v4/deep_dive_v4_52_1_lattice_orbit_minkowski.md` (`234` LOC)
  - `mathlib_project_rd2/MathlibEven.lean` (imports `MathlibEven.V4.LatticeOrbitMinkowski`)
- **Review Date**: `2026-12-01`
- **Gate 1 (Target Completion)**: **PASS** (`8 / 8` Mandatory Items `M1–M8` **Complete**)
- **Gate 2 (Mathematical Correctness & Independent Execution)**: **PASS** (Isolated `/tmp` clean build exit `0`, `3218` jobs, `52 / 52` audited declarations `BAD=[]`, `31 / 31` definitions live, `0` hygiene violations, `0` bibliographic or prose errors)
- **Overall v4.0 Acceptance Verdict**: **ACCEPTED — CONFIRMED ORIGINAL (v4.0 Flagship Candidate)**

---

## 1. Gate 1 — Target Completion (`M1–M8`, Must Pass)

Every mandatory item extracted during v4.0 Stage 1 screening is verified item-by-item against the Lean source (`MathlibEven/V4/LatticeOrbitMinkowski.lean`) and deep-dive report (`deep_dives_v4/deep_dive_v4_52_1_lattice_orbit_minkowski.md`):

| Item | Mandatory Requirement | Status | Verified Lean Declaration(s) & Line(s) | Deep-Dive Section |
| :---: | :--- | :---: | :--- | :--- |
| **M1** | State-recurrence $\iff$ orbit Minkowski sum, rational convex relaxation inclusion (+ exact Mathlib `ℚ` simplex equivalence), and static 2D IDP baseline | **Complete** | `mulVec2_eq_matrix_mulVec` (L79), `inReach_iff_state_recurrence` (L152), `inReach_implies_inConvReach` (L324), `inConvReach_iff_rat` (L336), `inConvReach_convex_comb` (L528), `inConvReach_dot_le` (L560), `identity_T0_zero_holes_all_k` (L590) | Section 3 |
| **M2** | Parabolic shear unimodularity (`Matrix.det`), exact vertical-strip convex relaxation, and discrete reachability via Subset-Sum-Interval Lemma | **Complete** | `shearMat_det` (L689), `shearMat_pow` (L693), `sMax_sub_sMin` (L748), `exists_subset_sum_interval` (L764), `weighted_index_bounds` (L866), `parabolic_shear_convReach_iff` (L957), `parabolic_shear_reach_iff` (L1128) | Section 4 |
| **M3** | Exact blind-spot arithmetic characterization & sharp $m \in \{1, 2\}$ zero-hole phase transition | **Complete** | `parabolic_shear_hole_iff` (L1276), `parabolic_shear_phase_transition_m1_m2` (L1345) | Section 5 |
| **M4** | Unified exact hole count (`Nodup` list & Mathlib `Finset.card` / `Finset.Icc`) + two-regime closed-form polynomials & exact time–shear duality | **Complete** | `mem_shearHoleListForX` (L1392), `length_shearHoleListForX` (L1444), `parabolic_shear_unified_exact_hole_count` (L1463), `twelve_mul_shearHoleSum_Icc` (L1559), `parabolic_shear_closed_forms_and_duality` (L1585) | Section 6 |
| **M5** | General finite-order unimodular (`A ^ r = 1`) corner-monoid non-saturation permanent-hole obstruction | **Complete** | `inGenMonoid_sum` (L1652), `elliptic_corner_monoid_permanent_hole` (L1675) | Section 7 |
| **M6** | Explicit refutation of `"-I ∈ ⟨A⟩ ⇒ eventual healing"` via `rot90` ($k \ge 4$) and `rot60` ($k \ge 6$) on `P_tri` | **Complete** | `rot90_props` (L1773), `rot60_props` (L1783), `rot90_pow_eval` (L1808), `rot60_pow_eval` (L1818), `rot90_and_rot60_permanent_holes_refute_negI_healing` (L1843) | Section 8 |
| **M7** | Positive elliptic healing contrast (`S_1 rot90 S_1^{-1}` on `T_0`: hole at $k = 2$, healing at $k = 3$) + non-unimodular (`2 I_2`) & proper-sublattice (`U_diag`) failure boundaries | **Complete** | `s1Rot90_pow_eval` (L1959), `s1_rot90_healing_and_boundary_contrasts` (L1979) | Section 9 |
| **M8** | Clean Mathlib `v4.37.0-rc1` integration (`Matrix`, `Matrix.det`, `Finset`, `Rat`), `#print axioms` on ALL main theorems & supporting key lemmas, static hygiene, beginner-Lean English deep dive, zero unverified claims, Originality Input Packet | **Complete** | Verified independently below (`3218` build jobs, `52/52` axioms clean, `31/31` definitions live, `0` hygiene violations) | Sections 0–11 |

**Gate 1 Decision**: **PASS** (`8 / 8` Complete).

---

## 2. Gate 2 — Mathematical Correctness & Independent Execution (Must Pass)

### 2.1 Independent Isolated `/tmp` Build, Axiom Audit & Static Hygiene
An independent isolated copy of `mathlib_project_rd2` (excluding `.lake` and `.git`, symlinking `.lake/packages` read-only and copying `.lake/config`) was compiled from scratch in `/tmp` under standard sandbox mode:

1. **Isolated Compilation**:
   - Command: `lake build MathlibEven.V4.LatticeOrbitMinkowski`
   - Result: **Exit code `0`**, `Build completed successfully (3218 jobs)`, **0 errors, 0 warnings** (`Built MathlibEven.V4.LatticeOrbitMinkowski (5.6s)`).
   - Root import check: `MathlibEven.lean` line 6 imports `MathlibEven.V4.LatticeOrbitMinkowski`.
2. **Full Axiom Audit (`VerifyV4_52_1.lean`)**:
   - Command: `lake env lean VerifyV4_52_1.lean`
   - Result: **Exit code `0`**, **`52 / 52` audited main theorems and supporting lemmas** depend strictly on subsets of `{propext, Classical.choice, Quot.sound}` (`BAD = []`).
3. **Independent Static Hygiene & Dead-Definition Scan**:
   - `MathlibEven/V4/LatticeOrbitMinkowski.lean` (comments stripped): `sorry = 0`, `admit = 0`, `native_decide = 0`, custom `axiom = 0`, `unsafe = 0`, `partial def = 0`, `CJK = 0`, `local_path_leaks = 0`.
   - Dead definitions scan: `31 / 31` `def`/`abbrev`/`structure`/`inductive` declarations are actively used (`dead_defs = []`).
   - `VerifyV4_52_1.lean` & `deep_dives_v4/deep_dive_v4_52_1_lattice_orbit_minkowski.md`: `CJK = 0`, `local_path_leaks = 0`.

### 2.2 Mathematical Alignment & Formula Audit
Every core definition, quantifier, hypothesis, and prose formula was checked against `LatticeOrbitMinkowski.lean`:

- **Definitions & Mathlib Bridges (`Mat2Z`, `mulVec2_eq_matrix_mulVec` L79, `InReach` L144, `InConvReach` L272, `inConvReach_iff_rat` L336, `InHole` L278, `shearHoleSum` L1375)**:
  - `mulVec2_eq_matrix_mulVec` explicitly connects 2D integer pair action to Mathlib `Matrix.mulVec`; `shearMat_det`, `rot90_props`, `rot60_props`, and `s1_rot90_healing_and_boundary_contrasts` compute determinants via Mathlib `Matrix.det`.
  - `inConvReach_iff_rat` (L336) rigorously proves that the denominator-cleared integer formulation `InConvReach A U k p` is logically identical to standard rational (`ℚ`) convex combinations $r_{j,i} \in \mathbb{Q}_{\ge 0}$, $\sum_i r_{j,i} = 1$.
- **Parabolic Shear Exact Hole Count & Duality (`M2–M4`)**:
  - `parabolic_shear_phase_transition_m1_m2` (L1345) holds for all `k : ℕ` (including `k = 0`).
  - `parabolic_shear_unified_exact_hole_count` (L1463) certifies `Nodup`, exact membership in both `shearHoleList m k` and Mathlib `shearHoleFinset m k`, and exact equality of both `.length` and Mathlib `Finset.card` with `shearHoleSum m k = ∑ d ∈ Finset.Icc 1 (min (k - 1) (m - 2)), d * (k - d) * (m - 1 - d)`.
  - `parabolic_shear_closed_forms_and_duality` (L1585) certifies both closed-form polynomials (`12 * card = m(m-1)(m-2)(2k - m + 1)` for `3 ≤ m, m - 1 ≤ k`; `12 * card = (k+1)k(k-1)(2m - k - 2)` for `2 ≤ k ≤ m - 1`) and exact time–shear duality `card(m, k) = card(k + 1, m - 1)` for all `2 ≤ m, 1 ≤ k`.
- **Elliptic Permanent-Hole Obstruction & Refutation (`M5–M7`)**:
  - `elliptic_corner_monoid_permanent_hole` (L1675) holds for arbitrary finite-order `A ^ r = 1` (`r > 0`) and arbitrary `k ≥ r`.
  - `rot90_and_rot60_permanent_holes_refute_negI_healing` (L1843) proves permanent blind spots on `P_tri` for all `k ≥ 4` (`rot90`) and all `k ≥ 6` (`rot60`), cleanly refuting `"-I ∈ ⟨A⟩ ⇒ eventual healing"`.
  - `s1_rot90_healing_and_boundary_contrasts` (L1979) confirms `s1Rot90 = S_1 rot90 S_1^{-1} = !![1, -1; 2, -1]` has a blind spot `(1, 1)` at `k = 2` and heals completely at `k = 3`, contrasted with `twoId` (`det = 4`) and `U_diag` (permanent mod-2 parity obstruction for all `k ≥ 2`).
- **Unverified Prose & Citation Check**: Zero unverified prose claims and zero bibliographic errors found.

**Gate 2 Decision**: **PASS**.

---

## 3. Full Live 3-Dimensional Originality Audit

### 3.1 Verbatim Search Queries & Scope Consulted (`2026-12-01`)
- **Scope Consulted**: Live web retrieval across arXiv, *Electronic Journal of Combinatorics*, *Combinatorica*, *Interdisciplinary Information Sciences*, discrete-geometry / Ehrhart / control-reachability literature, Mathlib4 documentation, and public Lean 4 repositories.
- **Verbatim Queries Executed**:
  1. `"Haase" "Nill" "Paffenholz" "Santos" "Lattice points in Minkowski sums" "2008" "N11"`
  2. `"Granville" "Shakan" "Walker" "Effective Results on the Size and Structure of Sumsets" "Combinatorica" "2023"`
  3. `"Minkowski sum" "parabolic" OR "shear" "lattice" "holes" OR "unimodular" "reachable set" discrete-time`
  4. `"Ehrhart" OR "Khovanskii" "matrix" "orbit" "Minkowski sum" "lattice points" holes OR shear`
  5. `lean4 mathlib "Minkowski sum" OR "Integer Decomposition Property" OR "Ehrhart" OR "reachable set" lattice`

### 3.2 Closest Prior Art Sorted by Relevance (Statement, Proof & Formalization)

| Rank | Title, Author(s) & Date | URL | Exact Location / Inspection Status | Overlap Points | Substantive Differences |
| :---: | :--- | :--- | :--- | :--- | :--- |
| **1** | **Andrew Granville, George Shakan & Aled Walker**, *"Effective Results on the Size and Structure of Sumsets"*, *Combinatorica* 43: 1139–1178 (2023; `arXiv:2105.09181`); **A. G. Khovanskii** (1992); **Granville & Walker** (2021) | `https://arxiv.org/abs/2105.09181`, `https://doi.org/10.1007/s00493-023-00055-2` | arXiv abstract & journal record inspected (`To Be Verified`: full journal PDF not downloaded) | Establishes polynomial growth and effective interior-filling thresholds (leaving fixed corner defects) for *static* iterated sumsets $hB = B + \dots + B$ in $\mathbb{Z}^d$. | Explicitly credited in §11.3 for elliptic full-period interior filling. Does **not** cover aperiodic time-varying parabolic shear orbits $S_m^j T_0$ (whose normal fan fractures at every step), the unified exact hole-count formula $\sum_{d=1}^{\min(k-1, m-2)} d(k-d)(m-1-d)$, the $m \le 2$ zero-hole phase transition, the exact time–shear duality, or the discrete-control refutation of `"-I ∈ ⟨A⟩ ⇒ healing"` via `rot90`/`rot60` on $P_{\mathrm{tri}}$. |
| **2** | **Christian Haase, Benjamin Nill, Andreas Paffenholz & Francisco Santos**, *"Lattice Points in Minkowski Sums"*, *Electron. J. Combin.* 15(1), Note N11 (2008); **N. Fakhruddin** (2002); **S. Ogata** (2006) | `https://www.combinatorics.org` (*EJC* 15(1) N11) | Abstract & journal metadata verified (`To Be Verified`: full 5-page PDF not downloaded) | Proves static 2D Minkowski sum surjectivity $(P \cap \mathbb{Z}^2) + (Q \cap \mathbb{Z}^2) = (P + Q) \cap \mathbb{Z}^2$ when the normal fan of $P$ refines that of $Q$. | Corresponds only to our static baseline (`identity_T0_zero_holes_all_k`). Our main theorems analyze *dynamic matrix-orbit* Minkowski sums $\sum_{j<k} A^j U$ where normal-fan compatibility breaks continuously under parabolic shears or finite-order rotations. |
| **3** | Discrete-time linear control reachability & Discrete Convex Analysis ($M^\natural$-convexity / total unimodularity) | Standard control & discrete convexity literature | Survey summaries inspected (`To Be Verified`: domain monographs not opened) | Represents discrete-time reachable sets as Minkowski sums $\sum_{j<k} A^j U$ and studies absence of integrality gaps under total unimodularity. | Does not derive the exact parabolic shear blind-spot census, two-regime linear/cubic laws, time–shear duality, or the finite-order unimodular corner-monoid permanent-hole obstruction theorem. |
| **4** | Mathlib4 (`Convex`, `convexHull`, `Matrix.det`, `Finset`) & external Lean 4 Ehrhart / IDP / quantized-reachability projects | Mathlib4 docs & arXiv search summaries | Search summaries inspected (`To Be Verified`: external repos not cloned) | Mathlib provides general convex sets/hulls and `Matrix`; separate external Lean 4 efforts examine static Ehrhart/IDP conjectures or quantized neural reachability. | **No overlap found within the scope of this search** in Mathlib4 or public Lean 4 repos for lattice-polytope orbit Minkowski sum holes, parabolic shear exact hole-count formulas, time–shear duality, or finite-order elliptic corner-monoid permanent-hole obstructions. |

### 3.3 Three-Dimensional Originality Synthesis
- **Statement Originality**: **Strong**. The aperiodic parabolic shear exact blind-spot formula $\sum_{d=1}^{\min(k-1, m-2)} d(k-d)(m-1-d)$, sharp $m \in \{1, 2\}$ phase transition, two-regime linear/cubic polynomials, exact time–shear duality $|\mathrm{Hole}_k(S_m, T_0)| = |\mathrm{Hole}_{m-1}(S_{k+1}, T_0)|$, general finite-order corner-monoid obstruction, and explicit `rot90`/`rot60` refutation of `"-I ∈ ⟨A⟩ ⇒ healing"` have no overlap in the retrieved literature, while static IDP and Khovanskii/Granville–Shakan–Walker interior filling are transparently separated and credited.
- **Proof Originality**: **Strong**. The vertical-slice coupling of `weighted_index_bounds` with the constructive Subset-Sum-Interval Lemma (`exists_subset_sum_interval`), the index-reversal `Finset.sum_nbij` proof instantaneously exposing time–shear duality, and the periodic vertex-padding + linear-energy corner-monoid obstruction invariants are clean, conceptual, and reusable.
- **Formalization Originality**: **Complete**. **No overlap found within the scope of this search** in Mathlib4 or public Lean 4 repositories; cleanly integrates Mathlib `Matrix`, `Matrix.det`, `Matrix.mulVec`, `Finset.sum`, `Finset.card`, `Finset.Icc`, and `ℚ` (`inConvReach_iff_rat`).

---

## 4. Post-Acceptance Evaluation (Dimensions 3, 4 & 5 — Executed After Passing Gates 1 & 2)

- **Dimension 3 — Concrete Proof Insight**: **High**.
  - *Reusable mechanisms*: `inConvReach_iff_rat` (denominator-clearing bridge to genuine `ℚ` convex combinations), `exists_subset_sum_interval` + `weighted_index_bounds` (exact discrete vs. continuous vertical-slice duality), the `d = k - x` index reversal exposing exact time–shear duality, and `elliptic_corner_monoid_permanent_hole` (general finite-order permanent-hole engine paired with linear-energy monoid invariants).
  - *Sharp boundary taxonomy*: Separates parabolic ($m \le 2$ zero-hole vs. $m \ge 3$ growing blind spots), elliptic healing (`s1Rot90` on `T0`: hole at $k=2$, healed at $k=3$), elliptic permanent holes despite $-I \in \langle A \rangle$ (`rot90`/`rot60` on `P_tri`), non-unimodular modular sieve (`2 I_2`), and proper-sublattice parity (`U_diag`).
- **Dimension 4 — English Readability & Beginner-Lean Accessibility**: **High**.
  - 100% English, zero local machine paths, zero CJK characters, zero bibliographic errors.
  - §0 and §2 introduce lattice polytopes, IDP, Minkowski sums, normal fans, Khovanskii stabilization, Mathlib `Matrix`/`Matrix.det`/`Matrix.mulVec`, `ℚ` convex combinations, `Finset.Icc`, and additive submonoids on first use with exact citations and Mathlib module paths.
  - Every mathematical claim carries `[Lean-Verified]` or `[Cited-Verified]`, and the 1-to-1 `M1–M8` table aligns cleanly to exact Lean lines.
- **Dimension 5 — Source-Backed Originality & Comparative Note**: **CONFIRMED ORIGINAL (v4.0 Flagship Candidate — Tied Top Tier with `R01: 06-1` and `R02: 08-2`)**.
  - *Comparative strengths alongside `R01 (06-1)` & `R02 (08-2)`*: All three accepted v4.0 cases (`R01`, `R02`, `R04`) meet the top flagship bar (ties allowed). `R04 (52-1)` stands out for zero bibliographic or prose blemishes whatsoever, an unusually crisp closed-form exact enumeration & duality symmetry (`parabolic_shear_closed_forms_and_duality`), genuine `ℚ` + `Matrix.det` + `Finset.Icc` Mathlib integration (`52/52` audited declarations), and an incisive refutation of the natural `"-I ∈ ⟨A⟩ ⇒ healing"` conjecture.

---

## 5. Final Verdict
- **Gate 1**: **PASS** (`M1–M8` all Complete)
- **Gate 2**: **PASS** (Isolated `/tmp` build exit `0`, `3218` jobs, `52 / 52` declarations strictly within `{propext, Classical.choice, Quot.sound}`, `31 / 31` definitions live, `0` hygiene violations, `0` unverified claims, `0` citation errors)
- **Acceptance Status**: **ACCEPTED — CONFIRMED ORIGINAL (v4.0 Flagship Candidate)** — ready for Coordinator archiving and GitHub publication.
