# Independent Stage-3 Review (v4.0): Case `R27 (39-2)` — Discrete 1-Lipschitz Abel Equations, Four-Tier Obstruction Separation, and the Bottleneck Level-Pigeonhole Phase Transition for Monotone $k$-th Iterative Roots in $\mathcal{O}_n$

- **Case ID**: `R27 (39-2)` — `MonotoneIterativeRoots.lean` *(Final Case of the v4.0 Full Redo Campaign)*
- **Track & R&D Window**: Odd Track — R&D Window #1 (`mathlib_project/`)
- **MSC2020 Cross-Domain Route**: `39B12` (Iteration theory, iterative and composite functional equations) $\longrightarrow$ `20M20` (Finite order-preserving transformation monoid $\mathcal{O}_n$)
- **Reviewed Artifacts**:
  - `mathlib_project/MathlibProject/V4/MonotoneIterativeRoots.lean` (`1,600` lines, `84` top-level declarations: `27` definitions/abbreviations/scoped instances + `57` theorems/lemmas, namespace `MonotoneIterativeRootsV4`)
  - `mathlib_project/VerifyV4_39_2.lean` (`39` lines, `30/30` flagship theorems & supporting lemmas audited via `#print axioms`)
  - `mathlib_project/deep_dives_v4/deep_dive_v4_39_2_monotone_iterative_roots.md` (`158` lines, 100% English, post-patch re-verified and mirrored byte-for-byte to `workspace/deep_dives/deep_dive_39_2_monotone_iterative_roots.md` and `mathlib_project/deep_dives/deep_dive_39_2_monotone_iterative_roots.md`)
- **Stage-3 Verdict**: **PASS — Tier 1 Verified Flagship Original** *(passed after Gate-2 bibliographic patch fixing 4 reference metadata entries)*

---

## 1. Executive Decision Summary

Case `R27 (39-2)` completes the `25 / 25` v4.0 redo campaign cleanly and earns **Tier 1 Verified Flagship Original**:

1. **Genuine Cross-Domain Discovery (`39B12 × 20M20`)**: Classical functional-equation iteration theory (Isaacs 1950 on unordered $\mathcal{T}_X$; Kuczma 1968, Targonski 1981, Zdun 2000/2014/2017, Zhang 1997 on continuous real intervals/circles) loses the discrete finite-chain capacity rigidity completely (on $\mathbb{R}$, $T_s(x) = \max(0, x-s)$ trivially admits $T_{s/k}$ for all $k, s$), while finite order-preserving transformation semigroup literature (Higgins 1993, Fernandes 2001, Laradji & Umar 2006, Ganyushkin & Mazorchuk 2009, East 2010, Bugay–Yağcı–Ayık 2019, Yağcı & Ayık 2026) studies enumeration, Green's relations, ranks, presentations, and isolated subsemigroups rather than exact $k$-th iterative root existence dichotomies or discrete Abel obstructions.
2. **Complete Structural Theory (`M1`–`M9` + `OrderDual` Separation)**:
   - Establishes fixed-point rigidity (`M1`), independent left/right half-basin decoupling (`M2`), multi-basin & single-basin step-gap necessity (`M3`), and the discrete 1-Lipschitz Abel height hierarchy $R_n^{(k)} \subseteq A_n^{(k)} \subseteq G_n^{(k)}$ via `Nat.find` (`M4`);
   - Proves the universal **bottleneck level-pigeonhole upper bound** (`M5`: $k \nmid s \implies n \le s + k\lfloor s/k \rfloor + 1$), the universal **5-piece closed-form monotone root** `piecewiseRootTs` (`M6`), and the **exact divisibility–capacity phase transition** (`M7`): $(\exists f \in \mathcal{O}_n,\, f^k = T_s) \iff k \mid s \lor n \le s + k\lfloor s/k \rfloor + 1$;
   - Gives purely structural zero-enumeration **four-tier separation witnesses** at $k = 2$ ($n = 4, 6, 6, 7, 8$, separating $R_n^{(2)} \subsetneq A_n^{(2)} \cap I_n^{(2)} \subsetneq A_n^{(2)} \subsetneq G_n^{(2)}$) (`M8`);
   - Transfers the exact phase transition to truncated right shifts $R_s$ via native Mathlib4 `GaloisConnection` adjunction (`M9`), and proves via native `OrderDual` / `OrderIso` conjugation (`revFinEquiv`, `conjDual`) that Galois adjunction and `OrderDual` conjugation are **strictly distinct dualities** on $\mathcal{O}_n$ (`witnessGaloisVsDual = (0, 1, 1)` on `Fin 3`), even though both agree on the truncated shift family (`rightAdjoint T_s = conjDual T_s = R_s`).

---

## 2. Gate 1 — Item-by-Item Pre-Coding Checklist Audit (`M1`–`M9` + `OrderDual`)

All `9 / 9` pre-coding checklist requirements plus the `OrderDual` separation companion are **Complete**, with exact verified declarations and `#L` anchors in `MathlibProject/V4/MonotoneIterativeRoots.lean`:

| Item | Requirement | Lean 4 Declarations & Verified Anchors | Deep Dive Section | Status |
| :---: | :--- | :--- | :---: | :---: |
| **M1** | No nontrivial periodic orbits in $\mathcal{O}_n$; $\operatorname{Fix}(f^k) = \operatorname{Fix}(f)$ ($\forall k \ge 1$); root fixes $\operatorname{Fix}(g)$ pointwise | `monotone_chain_no_nontrivial_cycles` (`#L128`), `root_fixes_fixed_points` (`#L154`) | §4, §5.1 | **Complete** |
| **M2** | Independent $f$-invariance of `LeftHalfBasin` and `RightHalfBasin` around every fixed point of $g$ | `LeftHalfBasin` (`#L164`), `RightHalfBasin` (`#L168`), `half_basin_decoupling` (`#L175`) | §4, §5.1 | **Complete** |
| **M3** | Multi-basin & single-basin contracting/expanding step-gap necessity ($R_n^{(k)} \subseteq G_n^{(k)}$) | `IsStrictlyContractingToZero` (`#L214`), `contracting_step_gap_necessity` (`#L240`) | §4, §5.1 | **Complete** |
| **M4** | Discrete 1-Lipschitz Abel height necessity via `Nat.find` (`orbitHeight`), proving $R_n^{(k)} \subseteq A_n^{(k)} \subseteq G_n^{(k)}$ | `IsDiscreteAbelRoot` (`#L342`), `orbitHeight` (`#L369`), `discrete_abel_lipschitz_necessity` (`#L500`) | §1, §4, §5.1 | **Complete** |
| **M5** | Universal bottleneck level-pigeonhole upper bound ($k \nmid s \implies n \le s + k\lfloor s/k \rfloor + 1$) | `truncatedLeftShift` (`#L539`), `bottleneck_level_pigeonhole_bound` (`#L556`) | §1, §4, §5.2 | **Complete** |
| **M6** | Universal 5-piece closed-form monotone root `piecewiseRootTs` satisfying $f^k = T_s$ | `piecewiseRootAux` (`#L782`), `piecewiseRootTs` (`#L818`), `explicit_piecewise_root_Ts` (`#L825`) | §1, §4, §5.3 | **Complete** |
| **M7** | Exact divisibility–capacity dichotomy for $T_s$: $(\exists f \in \mathcal{O}_n, f^k = T_s) \iff k \mid s \lor n \le s + k\lfloor s/k \rfloor + 1$ | `truncated_shift_exact_dichotomy` (`#L936`) | §1, §4, §5.3 | **Complete** |
| **M8** | Purely structural zero-enumeration four-tier separation witnesses at $k = 2$ ($n = 4, 6, 6, 7, 8$) | `witnessG4` (`#L987`), `witnessG6FixedSwap` (`#L1005`), `witnessG6StepGap` (`#L1028`), `witnessG8` (`#L1052`), `four_tier_separation_witnesses` (`#L1098`) | §1, §4, §5.4 | **Complete** |
| **M9** | Native Mathlib4 `GaloisConnection` adjoint duality & right-shift dichotomy for $R_s$ + `OrderDual` conjugation & strict separation | `rightAdjoint` (`#L1275`), `leftAdjoint` (`#L1306`), `truncatedRightShift` (`#L1394`), `galois_adjoint_root_duality` (`#L1417`), `revFinEquiv` (`#L1490`), `conjDual` (`#L1503`), `orderDual_vs_galois_duality` (`#L1574`) | §1, §4, §5.5 | **Complete** |

---

## 3. Gate 2 — Mathematical, Computational, Build & Bibliographic Audit

### 3.1 Isolated Clean Build & Axiom Audit
An isolated clean build directory was constructed under `/tmp` (linking only `.lake/packages`), compiling `MathlibProject.V4.MonotoneIterativeRoots` from scratch and executing `lake env lean VerifyV4_39_2.lean`:

- **Isolated Clean Build**: **`BUILD_EXIT=0`** in **`5.94s`** (`2,052` jobs, **`0` errors**, **`0` warnings**, **`0` `maxHeartbeats`**).
- **Standalone Axiom Audit (`VerifyV4_39_2.lean`)**: **`VERIFY_EXIT=0`** in **`2.83s`** — **`30 / 30`** audited declarations (all 9 main theorems `M1–M9`, `orderDual_vs_galois_duality`, and 20 core supporting lemmas) depend strictly on **`[propext, Classical.choice, Quot.sound]`** (`0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` custom axioms).

### 3.2 Static Hygiene & Mirror Sync Audit
- **`MonotoneIterativeRoots.lean`** (`1,600` lines, `78,133` bytes): `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom `axiom`, `0` `unsafe`, `0` `partial `, `0` `implemented_by`, `0` `@[extern`, `0` `maxHeartbeats`, `0` `maxRecDepth`, `0` dead defs across all `27` definitions/abbreviations/scoped instances, `0` CJK characters, `0` local home-directory path leaks.
- **`VerifyV4_39_2.lean`** (`39` lines): `0` forbidden tokens, `0` CJK, `0` local home-directory path leaks.
- **Deep Dive & Standing Rule #4 Mirrors**: `deep_dive_v4_39_2_monotone_iterative_roots.md` (`158` lines) is byte-identical (`True`) to both `workspace/deep_dives/deep_dive_39_2_monotone_iterative_roots.md` and `mathlib_project/deep_dives/deep_dive_39_2_monotone_iterative_roots.md`, with `0` CJK and `0` local home-directory path leaks.

### 3.3 Definitions, Quantifiers & Independent Python Verification
Direct inspection of `monotone_chain_no_nontrivial_cycles` (`#L128`), `half_basin_decoupling` (`#L175`), `contracting_step_gap_necessity` (`#L240`), `discrete_abel_lipschitz_necessity` (`#L500`), `bottleneck_level_pigeonhole_bound` (`#L556`), `explicit_piecewise_root_Ts` (`#L825`), `truncated_shift_exact_dichotomy` (`#L936`), `four_tier_separation_witnesses` (`#L1098`), `galois_adjoint_root_duality` (`#L1417`), and `orderDual_vs_galois_duality` (`#L1574`) confirms clean universal quantification over native `On n := Fin n →o Fin n`, `GaloisConnection`, `OrderDual`, `OrderIso`, and `Nat.find`.

Independent Python stdlib verification reproduced every theorem and witness from scratch:
- **5-piece closed-form monotone root (`M6`)**: Verified monotonicity and exact identity $f^k = T_s$ across all $k \in \{2, 3, 4, 5\}$, $s \in \{1, \dots, 9\}$ with $k \nmid s$, and every $n \in \{1, \dots, s + k\lfloor s/k \rfloor + 1\}$.
- **Sharp phase-transition threshold (`M5` + `M7`)**: Exhaustive DFS search over all contracting monotone maps on $\mathrm{Fin}\,n$ independently confirmed exact solvability at $n = n_{\mathrm{crit}}$ and non-existence at $n = n_{\mathrm{crit}} + 1$ for $(k, s) \in \{(2,1)\text{: }2/3,\; (2,3)\text{: }6/7,\; (3,1)\text{: }2/3,\; (3,2)\text{: }3/4,\; (3,4)\text{: }8/9\}$.
- **Four-tier separation witnesses (`M8`)**: Independently verified `witnessG4`, `witnessG6FixedSwap`, `witnessG6StepGap`, $T_3$ on $\mathrm{Fin}\,7$, and `witnessG8` (both 1-Lipschitz Abel height `h8 = (0,1,1,1,2,3,3,4)` and set-theoretic square root `r8 = (0,4,3,0,0,6,2,1)` exist, yet exhaustive search confirms no monotone square root exists).
- **Galois vs. `OrderDual` separation (`M9`)**: On `Fin 3` with $f = (0, 1, 1)$, verified `rightAdjoint f = (0, 2, 2) ≠ (1, 1, 2) = conjDual f`.

### 3.4 Live Bibliographic Verification & Gate-2 Patch Closure (`14 / 14` References Verified)
All 14 references in `## 7. References` were live-verified via web search. Initial submission contained four metadata errors that were caught under Gate-2 auditing and patched cleanly by R&D Window #1 across all three mirrored deep-dive copies:
1. **L. Bugay, M. Yağcı, & H. Ayık (2019)**: Corrected from `42, 1879–1891` to *Bull. Malays. Math. Sci. Soc.* **42**(3), 921–932 (DOI `10.1007/s40840-017-0529-1`).
2. **V. H. Fernandes (2001)**: Corrected from conflated `2000 Comm. Algebra 28(1), 243–254` to *"The monoid of all injective order preserving partial transformations on a finite chain"*, *Semigroup Forum* **62**(2), 178–204 (both `L48` and `L147`).
3. **M. Yağcı & H. Ayık (2026)**: Completed missing year/volume/pages via DOI `10.15672/hujms.1632145` as *Hacettepe J. Math. Stat.* **55**(1), 108–116 (both `L48` and `L154`).
4. **M. C. Zdun (2017)**: Corrected from `91, 1091–1105` to *Aequationes Math.* **91**(4), 785–800 (DOI `10.1007/s00010-017-0483-x`).

All remaining 10 references (East 2010, Ganyushkin & Mazorchuk 2009, Higgins 1993, Isaacs 1950, Kuczma 1968, Laradji & Umar 2006, Targonski 1981, Zdun 2000, Zdun & Solarz 2014, Zhang 1997) passed verbatim on first check.

---

## 4. Live 3-Dimensional Originality Audit

### 4.1 Verbatim Search Queries & Scope
- **Scope**: Live scholarly web search across iteration theory (`39B12`), functional equations, order-preserving transformation semigroups $\mathcal{O}_n$ (`20M20`), and local Mathlib4 checkout (`Order/Hom`, `Order/GaloisConnection`, `Order/OrderDual`, `Order/Iterate`).
- **Verbatim Queries**:
  1. `"iterative roots" "order-preserving" "finite chain" OR "O_n" OR "truncated shift" OR "discrete Abel" semigroup`
  2. `"Combinatorial results for semigroups of order-preserving mappings" Higgins 1993 AND "Combinatorial results for semigroups of order-preserving full transformations" Laradji Umar 2006`
  3. `"On iterative roots of homeomorphisms of the circle" Zdun 2000 AND "Recent results on iteration theory" Zdun Solarz 2014 AND "On convex iterative roots" Zdun 2017 AND "PM functions, their characteristic intervals and iterative roots" Zhang 1997`
  4. `"Combinatorial results for semigroups of order-preserving and" Bugay Yagci Ayik 2019 AND "On isolated subsemigroups of order-decreasing transformation semigroups" Yagci Ayik`
  5. `"The monoid of all injective order preserving partial transformations on a finite chain" Fernandes "Semigroup Forum" 2001 AND "Classical Finite Transformation Semigroups" Ganyushkin Mazorchuk 2009`

### 4.2 Closest Prior Literature (Sorted by Relevance)
1. **R. Isaacs (1950), *Canad. J. Math.* 2, 409–416**: Solves $f^k = g$ in unrestricted transformation semigroups $\mathcal{T}_X$ ($I_n^{(k)}$ tier); has no order-preservation constraint and is strictly separated from $R_n^{(2)}$ by `witnessG4`, `witnessG6FixedSwap`, and `witnessG8`.
2. **M. Kuczma (1968), G. Targonski (1981), M. C. Zdun (2000, 2014, 2017), W. Zhang (1997)**: Continuous/real/circle iterative root theory via continuous Abel equations and PM characteristic intervals; exhibits no integer bottleneck threshold $n_{\mathrm{crit}}(k, s) = s + k\lfloor s/k \rfloor + 1$ because $s/k \in \mathbb{R}$ always exists.
3. **P. M. Higgins (1993), V. H. Fernandes (2001), A. Laradji & A. Umar (2006), O. Ganyushkin & V. Mazorchuk (2009), J. East (2010), L. Bugay–M. Yağcı–H. Ayık (2019), M. Yağcı & H. Ayık (2026)**: Combinatorial and algebraic structure of $\mathcal{O}_n$ and subsemigroups; none study the discrete 1-Lipschitz Abel obstruction hierarchy or the truncated-shift $k$-th root phase transition.

### 4.3 Three-Dimensional Originality Verdict
- **Statement Originality (Tier 1 — Flagship Original)**: Exact universal divisibility–capacity phase transition $(\exists f \in \mathcal{O}_n, f^k = T_s) \iff k \mid s \lor n \le s + k\lfloor s/k \rfloor + 1$, exact discrete 1-Lipschitz Abel hierarchy $R_n^{(k)} \subseteq A_n^{(k)} \subseteq G_n^{(k)}$ with strict four-tier separation at $k = 2$, and exact right-shift duality paired with strict separation between `GaloisConnection` adjunction and `OrderDual` conjugation.
- **Proof Originality (Tier 1 — Flagship Original)**: Bottleneck height-level pigeonhole proof via injective $f$-descent on $I_0'$, universal 5-piece plateau-absorption root construction `piecewiseRootTs`, zero-enumeration structural proofs of all five separation witnesses, and Galois-adjunction vs. `OrderDual` transfer.
- **Formalization Originality (High — First in Lean 4 / Mathlib4)**: Zero prior Mathlib4 formalization of iterative roots in $\mathcal{O}_n$, discrete 1-Lipschitz Abel equations, bottleneck level-pigeonhole bounds, or truncated-shift root dichotomies — cleanly built on native `OrderHom`, `GaloisConnection`, `OrderDual`, `OrderIso`, and `Nat.find`.

---

## 5. Post-Acceptance Evaluation (Dimensions 3, 4, 5)

- **Dimension 3 — Mathematical Significance & Cross-Domain Depth (`4.9 / 5`)**: Crisp, self-contained, genuinely original theorem with an exact integer phase transition and sharp structural separations bridging `39B12` and `20M20`.
- **Dimension 4 — Formalization Engineering & Mathlib Integration (`5.0 / 5`)**: `1,600` LOC compiling in `5.94s` with `0` warnings, `30/30` clean standard axioms, `0` dead defs, zero instance diamonds (`scoped instance instMonoidOn`), and exemplary use of `OrderHom`, `GaloisConnection`, `OrderDual`, and `Nat.find`.
- **Dimension 5 — Reproducibility, Hygiene & Exposition (`5.0 / 5`)**: Crystal-clear exposition, exact anchor mapping, 3-way deep-dive mirror sync, and all `14/14` citations DOI-verified post-patch.

---

## 6. Final Verdict

**PASS — Tier 1 Verified Flagship Original** (`R27 / 39-2` accepted following Gate-2 bibliography patch; completes **`25 / 25` (`100%`)** of the v4.0 Full Redo Campaign, 3-way synced across `independent-reviews/v4/`, top-level `independent-reviews/`, and `independent-reviews/README.md`).
