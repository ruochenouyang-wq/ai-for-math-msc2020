# Project Summary — AI for Math (MSC2020 Cross-Domain Discovery & Lean 4 + Mathlib4 Formalization)

> **Snapshot Date**: `2026-12-23` · **Toolchain**: Lean 4 `v4.37.0-rc1` + Mathlib4 (`d62e7c02819d`)  
> **Release Status**: All **32** updated working-branch Lean 4 modules, `VerifyV4_*.lean` axiom harnesses, and technical notes are synchronized in this repository; independent v5.1 originality and correctness audits are complete across all **32** published cases. **Certified final release count: `0 / 32`** (`1 / 32` passed formal code-to-claim correctness re-check without external proofs; `31 / 32` require further formal, docstring, citation, or prose remediation before any final certification).

---

## 1. Executive Overview & Program Goals

This project investigated whether structured cross-domain pairings across the **MSC2020** (Mathematics Subject Classification) taxonomy can systematically surface nontrivial mathematical connections, sharp structural dichotomies, and counterexamples — and immediately ground them in kernel-checked **Lean 4 + Mathlib4** formalizations.

Across two parallel development tracks (15 modules in `MathlibProject/V4/` and 17 modules in `MathlibEven/V4/`), the program produced **32 published cross-domain formalizations** spanning algebra, order theory, measure theory, topology, combinatorics, matroids, finite geometry, dynamical systems, approximation theory, operator algebras, probability, game theory, control theory, coding theory, and quantum information.

Equally important to the mathematical code is the **audit methodology** that evolved during the project. After external mathematical scrutiny exposed prior-art overlaps, derivation-distance inflation, citation errors, and subtle mismatches between prose claims and formalized Lean types in the initial v4.0 release, the project instituted an independent, blind, multi-gate **v5.1 audit** across all 32 cases, retired all 32 legacy self-rated v4.0 review files and `comparative_evaluation.md`, and published complete case-by-case errata alongside the synchronized codebase.

---

## 2. Quantitative Summary of the Synchronized Codebase

| Metric | Value | Notes |
| :--- | :---: | :--- |
| **Published MSC2020 Cases** | **`32`** | `15` in [`MathlibProject/V4/`](mathlib_cases/MathlibProject/V4/) + `17` in [`MathlibEven/V4/`](mathlib_cases/MathlibEven/V4/) |
| **Total Lean 4 Code Size** | **`118,058` LOC** | `69,700` LOC (`MathlibProject/V4/`) + `48,358` LOC (`MathlibEven/V4/`); `+7,798` LOC over the initial 32-case baseline (`110,260` LOC) |
| **Standalone Verification Harnesses** | **`32` scripts** | [`mathlib_cases/VerifyV4_*.lean`](mathlib_cases/) (`632` Odd + `1,154` Even checks) |
| **Live-Verified `VerifyV4` Declarations** | **`1,786 / 1,786`** | `1,749` using subsets of `[propext, Classical.choice, Quot.sound]` + `37` axiom-free; `0` failures, `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms |
| **Technical Deep-Dive Notes** | **`32` notes** | [`deep_dives/`](deep_dives/), each prepended with a standardized v5.1 audit status and errata banner |
| **Legacy Artifacts Retired** | **`33` files removed** | All `32` legacy `reviews/review_v4_*.md` files and `docs/comparative_evaluation.md` deleted |

> **Important Scope Caveat**: Passing `VerifyV4_*.lean` proves that the `1,786` explicitly listed declarations are kernel-verified in Lean 4 using only standard axioms. On several modules, `VerifyV4_*.lean` checks a subset of all declarations in the `.lean` file, and kernel validity alone does **not** guarantee that English prose, titles, quantifiers, or literature attributions match the exact formalized Lean types. That gap is precisely what the v5.1 correctness and originality audits measured.

---

## 3. Evolution of Review Standards (`v4.0 → v5.0 → v5.1`)

The project underwent three distinct governance phases:

1. **Initial v4.0 Release (Rapid Build + Self-Rated Reviews)**  
   All 32 cases compiled cleanly with zero `sorry` and zero custom axioms, but the original v4.0 reviews suffered from confirmation bias: reviews were conducted with full visibility of author narratives, accepted generous `"Tier 1 Flagship"` labels, missed published parent theorems (and 1–5 line derivation reductions), and did not systematically enforce strict alignment between prose quantifiers and Lean type signatures.
2. **External Mathematical Feedback & Blind Stress-Testing**  
   Independent mathematical feedback identified concrete literature misses and short-derivation reductions across multiple flagship cases — including Akkaya & Ünlü (2023/2025) on finite-category Euler characteristics (`18-1`), Taylor–Hendrickx–Glineur (2017) on Bregman asymmetry (`26-2`), Bonato et al. (2025) lazy hypergraph burning (`57-2`), classical Chebyshev leading-coefficient factorization (`41-2`), an erroneous `"Faithful"` qualifier (`65-1`), and an explicit irrational-rotation outer-measure counterexample contributed by **an external contributor** refuting an open-problem claim in `28-2`.
3. **Independent v5.1 Multi-Gate Audit**  
   In response, the project rebuilt its evaluation protocol around five hard principles:
   - **Pure-Blind Prior-Art Search**: Literature and formal-library searches were run from sanitized mathematical restatements stripped of author names, citations, and novelty claims before viewing project notes or reviews.
   - **Derivation-Distance & Non-Double-Counting Rules**: Any theorem derivable in 1–5 lines from a published result (or via elementary algebraic reorganization) cannot carry a Tier 1/2 originality badge; overlapping corollary stacks cannot be double-counted.
   - **Exact Type-vs-Prose Fidelity (Rule L & Rule O)**: Titles, abstracts, executive summaries, and tables must match the exact Lean type signatures, hypotheses, and domains actually proved in the deliverable module — never overclaiming generality, minimality, uniqueness-as-existence, or unproved bridges.
   - **Strict Separation of Reviewer Test Scripts from Deliverable Proofs**: Any helper proof written by an auditor during verification is a test diagnostic (or new finding), never credit toward the deliverable's own proof obligations.
   - **Conditional Tier Governance**: Under the v5.1 standard, originality tiers are strictly conditional on formal correctness and documentation remediation; no unconditional Tier badge or final release certification is granted while correctness or attribution blockers remain open.

---

## 4. Program-Wide v5.1 Audit Results (`32` Cases)

### 4.1 Correctness & Claim-Fidelity Audit

- **Passed Formal Correctness Re-Check (without external proofs)**: **`1 / 32`** — Case **`93-2`** ([`BinaryKrylovHorizon.lean`](mathlib_cases/MathlibProject/V4/BinaryKrylovHorizon.lean), synced at `3,565` LOC / `39/39` `VerifyV4`). Even `93-2` remains held from final release certification pending minor attribution/alignment items (including classical Cohn 1962 attribution) and final spot-check sign-off.
- **Remediation Pending**: **`31 / 32`** cases require further Lean theorem strengthening, docstring repair, citation correction, or prose-to-type alignment before final certification. Crucially, the overwhelming majority of defects are **scope/prose/docstring/citation overclaims** (for example, proving uniqueness without existence in `60-2`, omitting `SeymourForbiddenMinorProp` in `55-1`'s title, claiming `γ(C_4) = 2` when Lean proved `≤ 2` in `91-2`, or mislabeling a cardinality threshold as a characteristic threshold in `16-1`), rather than kernel unsoundness.
- **Certified Final Release Sign-Off**: **`0 / 32`**.

### 4.2 Originality Tier Distribution (All Tiers Strictly Conditional)

| v5.1 Originality Bucket | Count | Cases | Interpretation |
| :--- | :---: | :--- | :--- |
| **Tier 1 Candidates — Disputed vs. Prior Backfill Reviews (`0` Unconditional Badges)** | **`5`** | `06-1`, `08-2`, `26-1`, `39-2`, `93-1` | Rated Provisional/Conditional Tier 1 in blind v5.1 review, but **all five conflict with earlier backfill reviews**: **`08-2`** has a critical **Provisional Tier 1 vs. Prior Tier 3** derivation-distance conflict on `M4`/`M6`; **`06-1`**, **`26-1`**, **`39-2`**, and **`93-1`** were calibrated at `Tier 2` / `Strong Tier 2` in earlier reviews. No Tier 1 badge is claimed without remediation and strict claim-by-claim reconciliation. |
| **Tier 2 — Jointly Locked Conditional** | **`6`** | `26-2`, `28-2`, `47-2`, `60-2`, `81-1`, `94-1` | `Tier 1` explicitly ruled out; genuine scoped mathematical or formalization substance identified, conditional on correctness remediation (and pending secondary literature checks on `26-2`, `28-2`, `47-2`). |
| **Tier 2 — Provisional (Pending Cross-Review Lock)** | **`13`** | `16-1`, `20-1`, `20-2`, `28-1`, `51-1`, `52-1`, `54-1`, `55-1`, `57-1`, `60-1`, `62-1`, `91-2`, `93-2` | Downgraded from legacy `Tier 1 Flagship` ratings; contain substantive scoped results or first-in-Mathlib4 formalizations, pending final correctness remediation and cross-review tier lock. |
| **Tier 3 — Locked Conditional (Expository / Prior-Art Overlap / Corollary Reduction)** | **`8`** | `17-2`, `18-1`, `37-1`, `39-1`, `41-2`, `51-2`, `57-2`, `65-1` | Zero surviving Tier 1/2 mathematical anchors after literature and derivation-distance audits; retained transparently as Lean 4 + Mathlib4 expository consolidations, refutations, and formalization benchmarks. |

See [`README.md`](README.md) for the complete 32-case table with exact MSC paths, prior-art cuts, known errata, and direct links to every deep-dive note and `.lean` module.

---

## 5. Key Mathematical & Formalization Highlights (Positive & Negative Results)

Even under strict v5.1 deflation, the synchronized `118,058`-line codebase contains substantial engineering achievements and mathematically instructive findings — including both positive constructions and sharp refutations:

### 5.1 Major Working-Branch Formalization Additions Now Synced (`+7,798` LOC)

- **`93-2` ([`BinaryKrylovHorizon.lean`](mathlib_cases/MathlibProject/V4/BinaryKrylovHorizon.lean), `3,565` LOC, `39/39`)**: Added characteristic-2 exact minimax horizon (`char2_exact_minimax_horizon`), an explicit `(4, 7)` odd-prime refutation (`refute_OddPrimeMinimaxHorizonProp_4_7`), and generality closures on `M2`/`M8`, alongside the infinite super-Davenport family $(t-1)(t^d-1)$ proving exact horizon $p(n-1)+1 > n(p-1)$.
- **`51-2` ([`CompleteArcGame.lean`](mathlib_cases/MathlibEven/V4/CompleteArcGame.lean), `5,557` LOC, `165/165`)**: Replaced an external script placeholder with a fully kernel-verified Lean 4 proof that the complete-arc game on $\mathrm{PG}(2, 9)$ is a $\mathcal{P}$-position (`M11c`), with zero `native_decide` and zero `sorry`.
- **`28-2` ([`CaratheodorySplitDefectMetric.lean`](mathlib_cases/MathlibEven/V4/CaratheodorySplitDefectMetric.lean), `3,220` LOC, `93/93`)**: Formalized the completeness separation (`M10`): metric completeness for finite measure-induced outer measures versus non-completeness of $(\mathcal{P}(X)/\!\sim, d_\Delta^p)$ for the Cantor-space submodular outer measure `cantorSubmodularOM` on `ℕ → Bool`. **External attribution**: the incomplete quotient counterexample was originally proposed by **an external contributor** via the irrational-rotation outer measure $m(A) = \lambda^*(A) + \lambda^*(A \cup T^{-1}A)$ on $S^1$ and is explicitly credited as such rather than claimed as a project discovery.
- **`47-2` ([`CSLHyperreflexivity.lean`](mathlib_cases/MathlibEven/V4/CSLHyperreflexivity.lean), `4,999` LOC, `49/49`)**: Formalized the `M10` same-side bottom tensor dichotomy (`csl_tensor_same_side_bottom_dichotomy`): $\dim_2^*(V \times V) = 4$ (additive) versus $\dim_2^*(V \times (C_1 \oplus A_3)) = 9/2 < 5$ and $\dim_2^*((C_1 \oplus A_3)^2) \le 9/2 < 6$.
- **`81-1` ([`WignerBlockingSets.lean`](mathlib_cases/MathlibProject/V4/WignerBlockingSets.lean), `10,445` LOC, `49/49`)**: Expanded with `ag23`/`ag25` Jamison lower bounds and rank-2 witness `ρ_10`, alongside ordered-field discrete Wigner covariance and $\mathbb{Z}[\zeta_5]$ SOS certificates on $\mathrm{AG}(2,5)$.
- **`39-1` ([`SincovStabilityChordal.lean`](mathlib_cases/MathlibEven/V4/SincovStabilityChordal.lean), `2,929` LOC, `53/53`)**: Added the explicit $N \times N$ triangulated square-grid unboundedness proof `M11` ($C_{\mathrm{HU}}(D_N) \ge N/2$ among finite graphs with $H^1(\mathrm{Cl}(G); F) = 0$).
- **`55-1` ([`MatroidPortHomology.lean`](mathlib_cases/MathlibProject/V4/MatroidPortHomology.lean), `7,973` LOC, `44/44`)**: Added `not_H3_asPhi`, `asStrip6`, and `submoduleModularRankSpace` (Vámos $V_8$ non-representability over arbitrary division rings) alongside the bidirectional `FinMatroid ↔ Matroid` bridge.
- **Additional Formal Refinements**: `20-1` (`klein_tower_left_order_card`, `kinf_not_finitely_generated`), `18-1` (`opfibProj`), `17-2` (Banach-space weak orbit-freeze equivalence `M10`), `26-2` (`odd_cycle` monotonicity/attainment closures), `37-1`, `57-2`, and `65-1` (removal of the erroneous `"Faithful"` qualifier).

### 5.2 Notable Mathematical Catches Surfaced by the v5.1 Audit

- **Domain Mismatch in Ribbon-Graph Jump Convexity (`57-1`)**: Blind review uncovered that `IsJumpMConvex` encodes Murota's (2019) jump $M^\natural$-convexity rather than constant-parity jump M-convexity, and exhaustive checking showed `gNeg5Ribbon` has **`0` same-parity violations** — meaning `M10(2)` does *not* refute Dress–Wenzel (1991) even valuated $\Delta$-matroids or Murota (2006) constant-parity jump M-concavity. Furthermore, the claimed minimality of $D_6$ (`m = 6`) as a strict 1-opt trap is false non-orientably (an explicit `m = 4` non-orientable trap exists).
- **Cardinality vs. Characteristic Obstruction (`16-1`)**: Constructing $\mathbb{F}_4$ ($\operatorname{char} = 2$, $|\mathbb{F}_4| = 4$) demonstrated that the `K_{3,1,3}` syntactic-faithfulness separation in `M9b` is **cardinality-sensitive** ($|K| = 2$ vs. $|K| \ge 3$), not characteristic-sensitive.
- **Uniqueness Without Existence (`60-2`) & Unproved Superlatives (`20-1`, `39-2`)**: Auditing exact Lean types against prose caught that `60-2`'s infinite-horizon `InSCE_inf` collapse theorems prove uniqueness (`InSCE_inf → q = Bin(...)`) without proving existence (`Bin(...) ∈ SCE_∞`), while `20-1` asserted `"Minimal Abelian Failure"` on $\mathbb{Z}^2$ without formalizing the rank $\le 1$ positive half.
- **Prior-Art & Citation Hygiene (`18-1`, `26-2`, `47-2`, `57-2`, `60-1`, `62-1`, `94-1`)**: Primary-source verification against arXiv and Crossref DOIs caught omitted parent theorems (Akkaya & Ünlü 2023/2025; Taylor–Hendrickx–Glineur 2017; Oikhberg 2007; Bonato et al. 2025; Pelekis–Ramon–Wang 2017; Falk 2002) as well as title/venue/DOI hallucinations in working-branch and legacy notes — all documented transparently in [`README.md`](README.md) and corrected in the synchronized `deep_dives/` notes.

---

## 6. Systemic Lessons Learned for AI-Assisted Mathematics

1. **Lean Compilation Is Necessary, Not Sufficient for Claim Correctness.**  
   Zero `sorry` and zero custom axioms certify that a Lean term inhabits its declared type, but do **not** check that the declared type matches the human-readable theorem statement in the title, abstract, or table. Unproved superlatives (`"minimal"`, `"sharp"`), missing converse directions, restricted index types (`Fin d` vs. `Fin m`), and hidden conditional hypotheses slip past the kernel unless audited type-by-type.
2. **Novelty Assessment Must Be Blinded Before Seeing Author Framing.**  
   Unblinded reviews consistently over-credited terminology translations across MSC domains as new theorems. Separating problem restatement (stripped of eponyms, citations, and novelty claims) from prior-art search revealed direct overlaps with established literature across 8 of 32 cases and downgraded 19 others from legacy `Tier 1 Flagship` claims to Tier 2.
3. **Derivation Distance Matters More Than Cross-Domain Packaging.**  
   Translating a theorem from one MSC code to another can yield clean formalizations and useful examples, yet if the main inequality or structural theorem follows in 1–5 lines from a published result in the parent field, its contribution is expository consolidation or formalization — not a new mathematical theorem.
4. **Every Bibliographic Reference Requires Primary-Source Verification.**  
   Model-generated bibliographies can combine authentic author names or arXiv identifiers with inaccurate titles, years, DOIs, or theorem scopes. Checking primary arXiv abstracts/HTML and Crossref metadata before publication is essential.
5. **External Contributions Must Be Attributed Clearly and Promptly.**  
   When an external counterexample or literature catch refutes or reshapes a published claim (as on `28-2`), both the Lean source file and the technical note must state the origin unambiguously rather than silently absorbing it.
6. **Auditors Must Never Credit Their Own Verification Scripts as Deliverable Proofs.**  
   During spot-checks, writing helper Lean files to test non-vacuity or boundary cases can inadvertently mask missing existence proofs in the deliverable itself. Verification harnesses must remain strictly diagnostic.

---

## 7. Reproducibility & Roadmap to Full Certification

### Reproducing All `1,786` Verified Declarations Locally

```bash
cd mathlib_cases
lake exe cache get
lake build
for f in VerifyV4_*.lean; do
  echo "=== $f ==="
  lake env lean "$f"
done
```

### Remaining Steps for Any Future Final Release Certification (`0 / 32 → 32 / 32`)

If this codebase is carried forward to full tri-party v5.1 release certification, four concrete workstreams remain:

1. **Resolve the 5 Disputed Tier 1 Candidates (`06-1`, `08-2`, `26-1`, `39-2`, `93-1`)**: Complete claim-by-claim reconciliation against earlier backfill derivation-distance analyses (especially the critical Tier 1 vs. Tier 3 conflict on `08-2`) under strict-prevails rules.
2. **Close Remaining Lean & Docstring Gaps (`31 / 32` Cases)**: Remediate every documented formal gap (such as `60-2` `SCE_∞` existence, `16-1` `M2` rectangular index & `GF(4)` cardinality wording, `57-1` `M10(2)` jump-$M^\natural$ / `D_6` minimality framing, `91-2` `γ(C_4) ≥ 2` & Miller covering bridge, `08-2` `-DautoImplicit=false` & `Rled` gap, and `20-2` docstring `27^3 = 19,683`), and expand `VerifyV4_*.lean` coverage where partial.
3. **Complete Pending Secondary Literature Checks (`26-2`, `28-2`, `47-2`)**: Resolve the remaining open literature-overlap queries that gate conditional Tier 2 locks.
4. **Independent Post-Remediation Re-Verification**: Perform full type-signature spot-checks (`≥30%` of claim-to-declaration rows per batch) and independent correctness re-audits before marking any case certified for final release.
