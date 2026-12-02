# Independent Peer-AI Stage-3 Verification & Originality Audit (v4.0) — R07 (Case `94-1`)

- **Case ID / Redo Slot**: `94-1` / `R07` (Odd Track, R&D Window #1)
- **Title**: Exact Field-and-Locality Dichotomy for Flat Exchange of Canonical $r$-Local-Repair Closure of Linear Codes (`94B05 -> 06A15 / 06C10`)
- **Review Date**: 2026-12-01
- **Reviewed Deliverables**:
  - Lean source: `mathlib_project/MathlibProject/V4/LocalRepairClosure.lean` (`2,435` lines)
  - Verification script: `mathlib_project/VerifyV4_94_1.lean` (`52` lines; `45` audited declarations)
  - Deep dive report: `mathlib_project/deep_dives_v4/deep_dive_v4_94_1_local_repair_closure.md` (`326` lines)
- **Overall Verdict**: **PASS — Tier 1 Verified Flagship Original (ACCEPTED — CONFIRMED ORIGINAL)**

---

## 1. Gate 1 — Mandatory Items Checklist Verification (`M1–M10`)

Every pre-coding mandatory item (`M1–M10`) from the Stage-1 clearance packet is checked item-by-item against the Lean source (`LocalRepairClosure.lean`) and the deep-dive report (`deep_dive_v4_94_1_local_repair_closure.md`):

| Item | Requirement | Lean Declaration(s) & Exact Lines | Deep-Dive Section | Status |
| :--- | :--- | :--- | :--- | :--- |
| `M1` | Native Mathlib `[Field F]`, `Submodule F (Fin n → F)`, `dualCode`, `hammingWt` via `Finset.card`, `clRClosure`/`clGlobClosure` as `ClosureOperator (Set (Fin n))`, monotonicity in `r`, saturation `n ≤ r + 1` | `IsBinaryField` (`L51`), `HasAtLeastThree` (`L55`), `dualCode` (`L125`), `dualCode_ortho_iff_span` (`L145–L242`), `hammingWt` (`L248`), `clRClosure` (`L385`), `clGlobClosure` (`L392`), `clR_closure_axioms` (`L427–L442`) | §2, §3.1, §4.1 | **Complete** |
| `M2` | Full Mac Lane–Steinitz exchange at `r = 1` over arbitrary `[Field F]` and arbitrary subset `A` (no flatness hypothesis), implying `FlatExchange C 1` | `cl1_full_maclane_steinitz_exchange` (`L482–L522`) | §3.2, §4.2 | **Complete** |
| `M3` | Universal field-independent `flat_eliminator` + universal binary `r = 2` flat exchange (`binary_r2_flat_exchange`) for all `n` and all `C` | `flat_eliminator` (`L530–L629`), `binary_r2_flat_exchange` (`L634–L795`) | §3.3, §4.3 | **Complete** |
| `M4` | Non-binary (`HasAtLeastThree F`) failure family at every `r ≥ 2`, length `n = 2r + 2` (yielding `[6, 3, 3]_F` at `r = 2`) | `hasAtLeastThree_iff_exists_beta` (`L83–L101`), `nonbinary_flat_exchange_failure` (`L1013–L1462`) | §3.4, §4.4, §6.1 | **Complete** |
| `M5` | Binary (`IsBinaryField F`) failure family at every `r ≥ 3`, length `n = 3r + 2` (yielding `[11, 7, 2]_F` at `r = 3`) | `binary_lift_span` (`L1524–L1538`), `binary_r_ge_3_flat_exchange_failure` (`L1544–L2039`) | §3.5, §4.4, §6.1 | **Complete** |
| `M6` | Complete `(F, r)` flat-exchange dichotomy: `(∀ n C, FlatExchange C r) ↔ (r = 1 ∨ (IsBinaryField F ∧ r = 2))` for all `[Field F]` and `r ≥ 1` | `flat_exchange_dichotomy` (`L2046–L2068`) | §3.6 | **Complete** |
| `M7` | Universal minimum failure length `n = 6` at `r = 2`: `FlatExchange C 2` holds over EVERY `[Field F]` for all `n ≤ 5` | `min_length_6_r2_flat_exchange` (`L802–L1005`) | §3.7, §4.5 | **Complete** |
| `M8` | Critical-point non-flat anatomy at `(IsBinaryField F, r = 2)`: catalytic failure on wheel `W_4` (`[8, 4, 3]_F`) AND non-catalytic non-flat failure on `W_5 + x` (`[11, 5, 3]_F`) | `binary_r2_catalytic_failure_w4` (`L2094–L2206`), `binary_r2_noncatalytic_nonflat_failure_w5` (`L2239–L2396`) | §3.8, §6.1 | **Complete** |
| `M9` | Concrete Mathlib `ZMod 2` and `ZMod 3` instantiations of the dichotomy and `n = 6` threshold | `isBinaryField_zmod2` (`L2406`), `hasAtLeastThree_zmod3` (`L2414`), `concrete_field_instantiations_zmod2_zmod3` (`L2420–L2431`) | §3.9 | **Complete** |
| `M10` | Clean Mathlib4 build, `#print axioms` on all main + supporting declarations strictly standard, zero dead defs / forbidden tokens / CJK / local path leaks, 100% English beginner-accessible deep dive + prior-art cuts + Originality Material Packet | `VerifyV4_94_1.lean` (`L1–L52`), `deep_dive_v4_94_1_local_repair_closure.md` (`L1–L326`) | §1, §5, §6, §7 | **Complete** |

**Gate 1 Result**: **PASS (`10 / 10 Complete`, zero gaps).**

---

## 2. Gate 2 — Mathematical Correctness, Isolated Build, Axioms, Witness & Hygiene Audit

### 2.1 Independent Isolated Clean Build & Axiom Verification
An independent isolated copy of `mathlib_project/` (excluding `.lake` and `.git`, symlinking `.lake/packages` read-only) was built from scratch in a clean temporary directory under `leanprover/lean4:v4.37.0-rc1`:
- **`lake build MathlibProject.V4.LocalRepairClosure`**: `BUILD_EXIT=0` (`10.7s`, `2,594 jobs`, **0 errors, 0 warnings**).
- **`lake env lean VerifyV4_94_1.lean`**: `VERIFY_EXIT=0` (`2.8s`). Every single one of the **45 / 45** audited declarations (all 10 main theorems + 35 supporting lemmas) depends strictly on a subset of `[propext, Classical.choice, Quot.sound]`, with **zero** `sorryAx`, **zero** `Lean.ofReduceBool`, and **zero** custom axioms.

### 2.2 Static Hygiene & Anchor Audit
Automated static scans across `LocalRepairClosure.lean` (`2,435` lines), `VerifyV4_94_1.lean` (`52` lines), and `deep_dive_v4_94_1_local_repair_closure.md` (`326` lines) verified:
- **Forbidden tokens** (`sorry`, `admit`, `native_decide`, custom `axiom`, `unsafe`, `partial def`, `implemented_by`, `extern`): **0**.
- **Dead definitions**: **0** (`74 / 74` named declarations are live).
- **CJK characters**: **0** across all three files.
- **Local absolute path leaks**: **0** across all three files.
- **Line-anchor audit**: 40 symbol-plus-line-anchor pairs checked in `deep_dive_v4_94_1_local_repair_closure.md`; every theorem and definition anchor matches `LocalRepairClosure.lean` exactly (the sole regex flag was prose shorthand `` `W_4` `` pointing to `binary_r2_catalytic_failure_w4` at `L2094–L2206`, which is exact).

### 2.3 Independent Python Verification of All `[Python-Verified]` Witness Codes (§6.1)
Every parity-check matrix constructed in `LocalRepairClosure.lean` (`L1025–L1031`, `L1553–L1558`, `L2074–L2080`, `L2210–L2218`) was extracted directly from the Lean source and checked via independent exhaustive codeword enumeration in pure Python:
1. **Non-binary $r = 2$ ($\beta = 1$) over $\mathbb{F}_3$** (`L1025–L1031`): confirmed `[n = 6, k = 3, d = 3]` with `dim(C^⊥) = 3` — exact match with §6.1.
2. **Binary $r = 3$ over $\mathbb{F}_2$** (`L1553–L1558`): confirmed `[n = 11, k = 7, d = 2]` with `dim(C^⊥) = 4` — exact match with §6.1.
3. **Wheel code $W_4$ over $\mathbb{F}_2$** (`L2074–L2080`): confirmed `[n = 8, k = 4, d = 3]` with `dim(C^⊥) = 4` — exact match with §6.1.
4. **Augmented wheel $W_5 + x$ over $\mathbb{F}_2$** (`L2210–L2218`): confirmed `[n = 11, k = 5, d = 3]` with `dim(C^⊥) = 6` — exact match with §6.1.

### 2.4 Direct Audit of Mathematical Definitions, Quantifiers & Prose-vs-Lean Consistency
Direct line-by-line inspection of `LocalRepairClosure.lean` confirms complete semantic alignment with the prose claims:
- `clR` (`L333`) and `clGlob` (`L345`) are defined inductively over the genuine orthogonal dual `dualCode C` of an arbitrary Mathlib `Submodule F (Fin n → F)`, avoiding any artificial restriction to fixed parity-check matrices.
- `dualCode_ortho_iff_span` (`L145–L242`) cleanly proves `dualCode (orthoSubspace rows) = inRowSpan rows` whenever `rows` contains an identity pivot submatrix, without dimension/rank axioms or circularity.
- `flat_eliminator` (`L530–L629`) eliminates non-`S`, non-`{z, y}` coordinates over ANY `[Field F]` by induction on `m ≤ n`, feeding cleanly into `binary_r2_flat_exchange` (`L634–L795`) where `1 + 1 = 0` forces simultaneous cancellation of `u`, `v`, and `y` in `h + gu + gv`.
- `min_length_6_r2_flat_exchange` (`L802–L1005`) splits cleanly on `|S| ≥ 2` vs `|S| ≤ 1` without any cardinality assumption on `F` (`n ≤ 5` forces at most one intermediate coordinate `v ∉ S ∪ {x, y}` when `|S| ≥ 2`, allowing a single scalar elimination `hx + sc • hv` of weight `≤ 3`).
- `flat_exchange_dichotomy` (`L2046–L2068`) quantifies universally over all `[Field F]` (via the section variable), all `r ≥ 1`, all `n : ℕ`, and all `C : Submodule F (Fin n → F)`.
- Both `binary_r2_catalytic_failure_w4` (`L2094–L2206`) and `binary_r2_noncatalytic_nonflat_failure_w5` (`L2239–L2396`) certify closure and flatness across all $2^4 = 16$ and $2^6 = 64$ dual codewords via kernel `decide` lifted to arbitrary binary fields `F` via `binary_lift_span` (`L1524–L1538`).
- **Minor non-blocking bibliographic note (for Coordinator editorial polish)**: In `deep_dive_v4_94_1_local_repair_closure.md` (`L304`) and `LocalRepairClosure.lean` (`L30`), the conference version of Dvir–Gopi–Gu–Wigderson is written `ITCS 2018`. The arXiv preprint appeared in 2018 (`arXiv:1805.05543`), while the conference proceedings were **ITCS 2019** (LIPIcs Vol. 124, pp. 32:1–32:20) and the journal version is *SIAM J. Comput.* **49**(3): 465–496 (2020). This does not affect any mathematical result or Gate-2 pass status.

**Gate 2 Result**: **PASS (zero mathematical, formalization, witness, axiom, or hygiene defects).**

---

## 3. Live 3-Dimensional Originality Audit (Statement, Proof, Formalization)

### 3.1 Verbatim Search Queries & Scope Consulted (2026-12-01)
- **Scope**: Live web search (`search_web`) covering arXiv, IEEE Xplore / *IEEE Trans. Inf. Theory*, SIAM (*SIAM J. Comput.*), LIPIcs (ITCS), *Combinatorica*, *Discrete Mathematics*, Mathlib4 source documentation, and public Lean 4 repositories.
- **Verbatim queries**:
  1. `"local repair" OR "locally recoverable" "closure operator" "exchange" OR "Mac Lane" OR "Steinitz" OR "flat"`
  2. `"spanoid" "exchange" OR "Mac Lane" OR "Steinitz" OR "flat" "Dvir" OR "Wigderson"`
  3. `"Westerback" OR "Grezet" "locally repairable" "matroid" "closure" "exchange"`
  4. `lean4 mathlib "locally recoverable" OR "local repair" OR "spanoid" OR "stopping set" OR "ClosureOperator" "exchange"`

### 3.2 Closest Prior-Art Matches (Sorted by Relevance)

1. **Dvir, Gopi, Gu & Wigderson — *"Spanoids — an abstraction of spanning structures, and a barrier for LCCs"***
   - **URL**: `https://epubs.siam.org/doi/10.1137/19M1248549` / `https://arxiv.org/abs/1805.05543`
   - **Date**: 2018 (arXiv), 2019 (ITCS), 2020 (*SIAM J. Comput.* **49**(3): 465–496)
   - **Exact Location**: Abstract & main framework (definition of $r$-spanoids derived from linear codes via dual codewords of weight $\le r + 1$, rank/closure of spanoids, and LCC rate/length lower-bound barriers). *[Note: full journal PDF not downloaded; verified from abstract and metadata — `To Be Verified` against full interior lemmas for any incidental remark on exchange axioms at small $r$.]*
   - **Overlap**: Studies the same underlying inference family generated by bounded-weight ($\le r + 1$) dual codewords of a linear code and defines the resulting closure operator (a linear $r$-spanoid).
   - **Substantive Difference**: Dvir et al. study extremal rank/dimension bounds and LCC lower-bound barriers for general abstract spanoids. They do **not** establish the exact `(F, r)` flat-exchange dichotomy (`r = 1` or `(|F| = 2, r = 2)`), the universal `n = 6` minimum-length threshold at `r = 2`, or the catalytic vs. non-catalytic non-flat exchange separation (`W_4`, `W_5 + x`) for linear-code $r$-local-repair closure.

2. **Westerbäck, Freij-Hollanti, Ernvall & Hollanti — *"On the Combinatorics of Locally Repairable Codes via Matroid Theory"***
   - **URL**: `https://ieeexplore.ieee.org/document/7539321` / `https://arxiv.org/abs/1501.00153`
   - **Date**: 2016 (*IEEE Trans. Inf. Theory* **62**(10): 5296–5315)
   - **Exact Location**: Sections II–V (matroidal characterization of $(n, k, d, r, \delta)$-LRCs via the unrestricted global vector matroid `M(C)`, rank function, circuits, and Singleton-type bounds). *[Abstract/summary verified; `To Be Verified` against full text for any discussion of truncated closure.]*
   - **Overlap**: Connects linear LRCs to matroid closure and flats of the global column matroid `M(C)`.
   - **Substantive Difference**: Operates exclusively in the global matroid `M(C)` (whose closure `clGlob` always satisfies full Mac Lane–Steinitz exchange), rather than studying the truncated canonical $r$-local-repair closure operator `clR C r` and where flat exchange survives or breaks down across `(F, r)`.

3. **Grezet, Freij-Hollanti, Westerbäck & Hollanti — *"Alphabet-Dependent Bounds for Linear Locally Repairable Codes Based on Residual Codes"***
   - **URL**: `https://ieeexplore.ieee.org/document/8809234` / `https://arxiv.org/abs/1901.08824`
   - **Date**: 2019 (*IEEE Trans. Inf. Theory* **65**(10): 6089–6100)
   - **Exact Location**: Main alphabet-dependent LRC bounds via matroid/residual-code methods. *[Abstract/metadata verified; `To Be Verified` against full text.]*
   - **Overlap**: Investigates how field size `|F|` governs combinatorial properties of linear LRCs.
   - **Substantive Difference**: Derives alphabet-dependent dimension/distance bounds (`k, d`) for LRCs rather than closure-theoretic exchange dichotomies for `clR C r`.

4. **Di, Proietti, Telatar, Richardson & Urbanke — *"Finite-Length Analysis of Low-Density Parity-Check Codes on the Binary Erasure Channel"***
   - **URL**: `https://ieeexplore.ieee.org/document/1003839`
   - **Date**: 2002 (*IEEE Trans. Inf. Theory* **48**(6): 1570–1579)
   - **Exact Location**: Section II (Tanner-graph stopping sets under iterative erasure decoding).
   - **Overlap**: Iterative single-erasure peeling over parity-check equations.
   - **Substantive Difference**: Depends on a specific chosen parity-check matrix / Tanner graph rather than the canonical basis-independent closure over all dual codewords of weight `≤ r + 1`, and studies erasure probability rather than exchange lattice axioms.

5. **Balogh, Bollobás & Morris — *"Graph bootstrap percolation"***
   - **URL**: `https://arxiv.org/abs/1007.4006`
   - **Date**: 2012 (*Random Structures & Algorithms* **41**(4): 413–440)
   - **Exact Location**: $K_3$-bootstrap percolation / weak saturation on graphs.
   - **Overlap**: Coincides with the graphic matroid special case `(|F| = 2, r = 2)` of `clR C 2` (completing triangles in a graph).
   - **Substantive Difference**: Studies extremal saturation/percolation thresholds for graph families rather than exchange properties of `clR C r` across arbitrary linear codes and fields.

6. **Mathlib4 (`Mathlib/Order/Closure.lean`, `Mathlib/Combinatorics/Matroid/Closure.lean`, `Mathlib/InformationTheory/Hamming.lean`)**
   - **URL**: `https://leanprover-community.github.io/mathlib4_docs/`
   - **Date**: Current (`v4.37.0-rc1`)
   - **Exact Location**: `ClosureOperator`, `Matroid.closure_exchange`, `hammingDist`.
   - **Overlap**: Provides general `ClosureOperator` and abstract matroid exchange APIs.
   - **Substantive Difference**: Contains zero formalization of linear-code $r$-local-repair closure, spanoids, stopping sets, or the `(F, r)` flat-exchange dichotomy.

### 3.3 Three-Dimensional Originality Verdict
- **Statement Originality**: **No overlap found within the scope of this search** for: (i) the exact `(F, r)` flat-exchange dichotomy (`FlatExchange C r` holds universally iff `r = 1` or `(|F| = 2, r = 2)`); (ii) the universal field-independent minimum failure length `n = 6` at `r = 2` (`min_length_6_r2_flat_exchange` + `[6, 3, 3]_F` sharpness); and (iii) the fine non-flat obstruction taxonomy at the critical point `(|F| = 2, r = 2)` distinguishing catalytic (`W_4`) vs. non-catalytic (`W_5 + x`) exchange failure.
- **Proof Originality**: **No overlap found within the scope of this search** for the unified `flat_eliminator` + binary `h + g_u + g_v` triple-cancellation proof (`binary_r2_flat_exchange`), the field-independent `n ≤ 5` case split + single-elimination proof (`min_length_6_r2_flat_exchange`), and the unified characteristic-agnostic scalar choice `β ∉ {0, -1}` (`hasAtLeastThree_iff_exists_beta`) powering the parametric `2r + 2` non-binary failure family.
- **Formalization Originality**: **No overlap found within the scope of this search** — first Lean 4 + Mathlib formalization of canonical $r$-local-repair closure (`ClosureOperator (Set (Fin n))`), its `(F, r)` flat-exchange dichotomy, and concrete `ZMod 2` / `ZMod 3` instantiations.

---

## 4. Post-Acceptance Evaluation (Dimensions 3, 4, 5)

- **Dimension 3 — Mathematical Depth & Proof Craft**: **Exemplary (Tier 1)**. The proof architecture is genuinely conceptual rather than brute-force: `flat_eliminator` isolates the global-flat elimination step once and powers both `binary_r2_flat_exchange` (via `1 + 1 = 0` simultaneous cancellation of `{u, v, y}`) and `min_length_6_r2_flat_exchange` (the `|S| ≤ 1` branch). The parametric infinite failure families (`n = 2r + 2` for `|F| ≥ 3, r ≥ 2` and `n = 3r + 2` for `|F| = 2, r ≥ 3`) use an exact identity-pivot characterization (`dualCode_ortho_iff_span`) that eliminates linear-algebra rank boilerplate cleanly.
- **Dimension 4 — Accessibility & Exposition (Set-Theory + Lean-Beginner Readability)**: **Strong**. The deep-dive report is 100% English, cleanly motivates local-repair closure from elementary linear equations before invoking Mathlib `ClosureOperator`, explains every proof mechanism intuitively (especially the binary `1 + 1 = 0` cancellation vs. non-binary `1 + β ≠ 0` obstruction), and anchors every claim to exact lines in `LocalRepairClosure.lean`.
- **Dimension 5 — Comparative Standing**: **Tier 1 Verified Flagship Original** (on par with the strongest accepted v4.0 cases `R01 (06-1)`, `R02 (08-2)`, `R03 (81-1)`, `R06 (60-1)`, and `R08 (91-2)`). Distinctive strengths: a sharp, complete if-and-only-if classification over *all* fields and *all* localities `r ≥ 1`, paired with an exact length threshold (`n = 6`) and a subtle structural separation (`W_4` vs. `W_5 + x`) explaining why flatness is genuinely indispensable at the binary `r = 2` boundary.
