# Deep Dive (v4.0): Quantitative Carathéodory Split-Defect Quasi-Pseudometrics on Outer Measure Spaces — Exact Asymmetric Bound, Submodular Dichotomy, Nonatomic Realization, and Sharp $\log_3 2$ Snowflake Metrization (`28A12 → 54E35`)

> [!WARNING]
> **v5.1 Independent Audit Status & Errata Notice (`2026-12-23`) — Case `28-2` (`28A12 → 54E35`)**
> - **Current Audit Tier / Status**: **Tier 2 (Locked Conditional — U-Check & Remediation Pending)** *(All tiers are conditional on formal and documentation remediation; legacy `v4.0` review reports and self-ratings have been retired and removed from this repository.)*
> - **Audit Summary & Known Errata**: **v5.1 errata**: `Tier 1` explicitly ruled out; open-problem claim at §5 `L106` (completeness of $(\mathcal{P}(X)/\!\sim, d_\Delta^p)$) is resolved negatively by an external counterexample originally proposed by **an external contributor** (the irrational-rotation submodular outer measure $m(A)=\lambda^*(A)+\lambda^*(A\cup T^{-1}A)$ on the circle $S^1$, alongside Cantor-space bit-flip `cantorSubmodularOM` and tail-$\sigma$-algebra audit variants) — **not yet formalized in this `67/67` repository snapshot**; `M5` submodularity is textbook (Denneberg 1994 / Huber–Strassen); strong $b$-metric terminology and missing prior-art citations (Frink 1937, Denneberg 1994, Schroeder 2006, Kirk–Shahzad 2014, Cobzaş 2018, Lovász 2023; plus working-branch citation-title fixes) require remediation; Conditional Tier 2 rests on direct power metrization (`M3+M6→M7`) subject to pending U-checks & correctness fixes. **Prior art**: Carathéodory (1914), Frink (1937), Halmos (1950), Macías–Segovia (1979), Denneberg (1994), Schroeder (2006), Paluszyński–Stempak (2009), Kirk–Shahzad (2014), Cobzaş (2018). **Formalized scope**: Carathéodory split defect $\Delta_m$, asymmetric quasi-triangle inequality, and chain-free power metrization for $0<p\le\log_3 2$.

- **Campaign Slot**: `P4-04` (Case `28-2`, Even Track — Phase 4 Wave 1)
- **Primary → Target MSC2020 Bridge**: `28A12` (Contents, measures, outer measures, capacities) → `54E35` (Metric spaces, metrizability)
- **Lean 4 / Mathlib4 Module**: `MathlibEven/V4/CaratheodorySplitDefectMetric.lean` (`1,996` lines, `63` public `theorem`/`lemma` declarations + `18` definitions, `0` dead definitions)
- **Standalone Axiom Audit**: `VerifyV4_28_2.lean` (`76` lines, `67 / 67` declarations audited: all `63` public theorems/lemmas plus all `4` native Mathlib4 `PseudoMetricSpace`/`MetricSpace` constructions; every declaration strictly $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$)
- **Toolchain**: `leanprover/lean4:v4.37.0-rc1` + offline Mathlib `v4.37.0-rc1`
- **Scope Summary** *(legacy v4.0 self-rating retired; see v5.1 notice above)*: upgrading Carathéodory's qualitative measurability criterion ($\Delta = 0$) into a quantitative split-defect geometry $d_\Delta(E, F) := \Delta_m(E \triangle F)$ on the power set $\mathcal{P}(X)$ of any finite outer measure space $(X, m)$, proving the exact asymmetric bound $\Delta_m(E \triangle F) \le \Delta_m(E) + \Delta_m(F) + \min(\Delta_m(E), \Delta_m(F))$, the $3/2$-vs.-$1$ submodular metric dichotomy (including every measure-induced outer measure $\mu^*$), the exact three-Venn-region / $|X| \le 3$ collapse, universal direct-power snowflake metrization $d_\Delta^p$ (without infimal chains) for $0 < p \le \log_3 2$, complete asymmetric cone attainability on `Fin 4`, a nonatomic 4-measure supremum witness on $[0, 4)$, sharp failure for every $p > \log_3 2$, and structural functoriality.

---

## 1. Executive Summary & Core Mathematical Narrative

Given a finite outer measure $m : \mathcal{P}(X) \to [0, \infty)$ (`MeasureTheory.OuterMeasure X` with $m(X) < \infty$), Carathéodory's 1914 criterion declares $E \subseteq X$ measurable iff the split excess
$$\delta_m(A; E) := m(A \cap E) + m(A \setminus E) - m(A) \ge 0$$
vanishes for every test set $A \subseteq X$. Taking the supremum over all test sets defines the **Carathéodory split defect**
$$\Delta_m(E) := \sup_{A \subseteq X} \big(m(A \cap E) + m(A \setminus E) - m(A)\big) \in [0, m(X)],$$
and the symmetric-difference functional $d_\Delta(E, F) := \Delta_m(E \triangle F)$, which quotients $\mathcal{P}(X)$ by the **entire Carathéodory $\sigma$-algebra** $\mathcal{C}(m)$ (in sharp contrast to the classical Fréchet–Nikodym pseudometric $d_{\mathrm{FN}}(E, F) = m(E \triangle F)$, which quotients only by null sets and is monotone).

> **Central Question**: Because $\Delta_m$ is *not* monotone in $E$ (even a subset of a non-measurable set can be Carathéodory-measurable, and vice versa), does $d_\Delta(E, F) = \Delta_m(E \triangle F)$ satisfy the triangle inequality? If not, what is its sharp quasi-triangle law, when does it collapse to a genuine metric ($K = 1$), and what is the exact critical snowflake exponent $p^*$ for which the **direct power** $d_\Delta^p$ (without Macías–Segovia infimal chains) is universally a true metric?

We prove in Lean 4 / Mathlib4 (zero `sorry`, zero `native_decide`) the complete structural answer:

1. **Quantitative Carathéodory Core & Pointwise $\mathcal{C}(m)$-Invariance (`M1`–`M2`)**:
   - $0 \le \Delta_m(E) \le m(X)$, $\Delta_m(E) = 0 \iff m.\mathrm{IsCaratheodory}(E)$, $\Delta_m(E^c) = \Delta_m(E)$, and for every $M \in \mathcal{C}(m)$, $\delta_m(A; E \triangle M) = \delta_m(A; E)$ holds **pointwise for every test set $A$**, yielding $\Delta_m(E \triangle M) = \Delta_m(E)$ (`M1`).
   - Finite and countable $1$-subadditivity hold for both unions and intersections: $\Delta_m(\bigcup_n E_n) \le \sum_n \Delta_m(E_n)$ and $\Delta_m(\bigcap_n E_n) \le \sum_n \Delta_m(E_n)$, recovering closure of $\mathcal{C}(m)$ as the $\Delta = 0$ slice (`M2`).
2. **Sharp Asymmetric Quasi-Triangle Law & Three-Venn-Region Collapse (`M3`–`M4`)**:
   - For every finite outer measure $m$ and all $E, F \subseteq X$, splitting $A$ first by $F$ and then splitting both $A \cap F$ and $A \setminus F$ by $E$ yields the **asymmetric bound**
     $$\Delta_m(E \triangle F) \le \Delta_m(E) + \Delta_m(F) + \min\big(\Delta_m(E), \Delta_m(F)\big) \le \frac{3}{2}\big(\Delta_m(E) + \Delta_m(F)\big)$$
     (`M3`).
   - Whenever **any** of the four Venn regions $E \cap F$, $E \setminus F$, $F \setminus E$, or $(E \cup F)^c$ is empty (in particular on any space with $|X| \le 3$, or whenever $E \subseteq F$, $E \cap F = \emptyset$, or $E \cup F = X$), the exact $K = 1$ triangle inequality $\Delta_m(E \triangle F) \le \Delta_m(E) + \Delta_m(F)$ holds unconditionally for every finite outer measure (`M4`).
3. **Submodular Global-Cut Collapse & $K = 1$ Metric Dichotomy (`M5`)**:
   - Every measure-induced outer measure $\mu.\mathrm{toOuterMeasure}$ is strongly subadditive (submodular) on **all** (even non-measurable!) subsets $A, B \subseteq X$, proved via Mathlib's measurable hull `toMeasurable`.
   - For any finite submodular outer measure $m$, $A \mapsto \delta_m(A; E)$ is monotone in $A$, collapsing $\Delta_m(E) = m(E) + m(E^c) - m(X)$ (which equals $\mu^*(E) - \mu_*(E)$ for finite measures), forcing the exact $K = 1$ triangle inequality $\Delta_m(E \triangle F) \le \Delta_m(E) + \Delta_m(F)$, and yielding native Mathlib4 `PseudoMetricSpace (Set X)` and `MetricSpace (Quotient (caratheodoryRel m))` instances at exponent $p = 1$.
4. **Why Asymmetric $a + 2b$ Unlocks Direct Power Metrization at $p^* = \log_3 2$ (`M6`–`M7`)**:
   - **Key Contrast with Generic Symmetric $3/2$-Quasimetrics**: For a generic symmetric $K$-quasimetric with $K = 3/2$ ($d(x, z) \le \frac{3}{2}(d(x, y) + d(y, z))$), **no direct power $d^p$ ($p > 0$) can be a metric**, because taking $d(x, y) = 1$, $d(y, z) = \varepsilon \to 0^+$, and $d(x, z) = \frac{3}{2}(1 + \varepsilon)$ gives $d(x, z)^p \to (\frac{3}{2})^p > 1 = \lim_{\varepsilon \to 0^+}(1 + \varepsilon^p)$!
   - Because our Carathéodory defect obeys the **strictly stronger asymmetric law** $d_\Delta(x, z) \le a + 2b$ (where $a = \max(d(x, y), d(y, z)) \ge b = \min(d(x, y), d(y, z)) \ge 0$), we prove via `HasDerivAt` and mean-value monotonicity around the unique critical point $t_0 = \min(1/(2^{1/(1-p)} - 2), 1)$ that
     $$(a + 2b)^p \le a^p + b^p \qquad \forall\, 0 < p \le \frac{\log 2}{\log 3},\; 0 \le b \le a$$
     (`M6`).
   - Consequently, `d(E, F) = (Δ_m(E △ F))^p` directly induces native Mathlib4 `PseudoMetricSpace (Set X)` and `MetricSpace (Quotient (caratheodoryRel m))` instances for **every** finite outer measure $m$ and **every** $0 < p \le \log_3 2$, with **zero** infimal-chain distortion (`M7`).
5. **Complete Asymmetric Cone Attainability, Nonatomic $[0, 4)$ Realization, & Sharp Failure Above $\log_3 2$ (`M8`)**:
   - Using positive homogeneity and sum subadditivity (`M9`), the linear combination $m_{d_E, d_F} = (d_E - d_F)\cdot(\delta_1 \vee \delta_3) + d_F \cdot m_4$ on `Fin 4` attains **every** triple $(d_E, d_F, d_E + 2 d_F)$ with $0 < d_F \le d_E$ (`M8a`).
   - On $\mathbb{R}$, the pointwise supremum $m_{\mathrm{nonat}} = \bigvee_{i=0}^{3} \nu_i^*$ of four Lebesgue-density Borel measures on $[0, 4)$ with weights $(1,2,2,0), (0,2,2,1), (2,1,0,2), (2,0,1,2)$ is **nonatomic** ($m_{\mathrm{nonat}}(\{x\}) = 0$ for all $x \in \mathbb{R}$) and attains $\Delta([0, 2)) = 1$, $\Delta([0, 1) \cup [2, 3)) = 1$, and $\Delta([1, 3)) = 3$ (`M8b`).
   - For **every** $p > \log 2 / \log 3$, $3^p > 2 = 1^p + 1^p$, so $d_\Delta^p$ strictly violates the triangle inequality on both the finite `Fin 4` witness and the nonatomic $[0, 4)$ witness (`M8c`).
6. **Structural Functoriality (`M9`)**:
   - Positive homogeneity $\Delta_{c \cdot m}(E) = c\,\Delta_m(E)$ for $c \in \mathbb{R}_{\ge 0}$, sum subadditivity $\Delta_{m_1 + m_2}(E) \le \Delta_{m_1}(E) + \Delta_{m_2}(E)$, exact direct-sum additivity $\Delta_{m_1 \oplus m_2}(E) = \Delta_{m_1}(\mathrm{inl}^{-1} E) + \Delta_{m_2}(\mathrm{inr}^{-1} E)$ on $X \oplus Y$, and pullback inequality $\Delta_{m.\mathrm{comap}\,f}(f^{-1}(E)) \le \Delta_m(E)$ with equality whenever $f$ is surjective.

---

## 2. Beginner-Friendly Glossary & Mathlib4 Entry Points

Designed for a reader familiar with basic set theory and introductory Lean 4:

| Concept | Plain-Language Meaning | Literature Entry Point | Mathlib4 / Module Entry Point |
| :--- | :--- | :--- | :--- |
| **Outer Measure & Carathéodory Measurability** | A set function $m : \mathcal{P}(X) \to [0, \infty]$ with $m(\emptyset) = 0$, monotonicity, and countable subadditivity; $E$ is Carathéodory-measurable if $m(A) = m(A \cap E) + m(A \setminus E)$ for every $A$. | Carathéodory (1914), *Nachr. Ges. Wiss. Göttingen*, 404–426 `[Cited-Verified]` | `Mathlib.MeasureTheory.OuterMeasure.Caratheodory`: `OuterMeasure`, `OuterMeasure.IsCaratheodory`, `isCaratheodory_iff_le'` |
| **Carathéodory Split Defect $\Delta_m(E)$** | The worst-case additive excess $\sup_A (m(A \cap E) + m(A \setminus E) - m(A))$; vanishes iff $E$ is Carathéodory-measurable. | Original quantitative lift of Carathéodory (1914) | `splitDefect`, `caratheodoryDefect`, `caratheodoryDefect_eq_zero_iff` |
| **Symmetric Difference $E \triangle F$ & Fréchet–Nikodym Metric** | $E \triangle F = (E \setminus F) \cup (F \setminus E)$; classically $d_{\mathrm{FN}}(E, F) = \mu(E \triangle F)$ mods out null sets, whereas $d_\Delta(E, F) = \Delta_m(E \triangle F)$ mods out the entire $\sigma$-algebra $\mathcal{C}(m)$. | Halmos (1950), *Measure Theory*, Van Nostrand, §40 `[Cited-Verified]` | `symmDiff`, `caratheodoryRel`, `Quotient (caratheodoryRel m)` |
| **Submodular (Strongly Subadditive) Outer Measure** | An outer measure satisfying $m(A \cup B) + m(A \cap B) \le m(A) + m(B)$ for all $A, B \subseteq X$; holds automatically for every measure-induced outer measure $\mu^*$. | Standard measure & capacity theory | `Mathlib.MeasureTheory.Measure.Basic`: `toMeasurable`, `measure_union_add_inter`; `IsSubmodular`, `measure_toOuterMeasure_isSubmodular` |
| **Snowflake Metrization $d^p$ & Infimal Chains** | Raising a quasi-metric to a power $p \in (0, 1]$ can restore the triangle inequality; generic $K$-quasimetrics require infimal chains, while our asymmetric $a + 2b$ law admits direct powers $d_\Delta^p$ for $0 < p \le \log_3 2$. | Macías & Segovia (1979), *Adv. Math.* **33**(3), 257–270; Paluszyński & Stempak (2009), *Proc. Amer. Math. Soc.* **137**(12), 4307–4312 `[Cited-Verified]` | `Mathlib.Topology.MetricSpace.Defs`: `PseudoMetricSpace`, `MetricSpace`; `Mathlib.Analysis.Calculus.Deriv.MeanValue`: `monotoneOn_of_deriv_nonneg`; `concave_barrier_log3_2`, `snowflakeQuotientMetricSpace` |
| **Nonatomic Outer Measure & Pullback `comap`** | An outer measure giving every singleton zero mass (`m {x} = 0`); the pullback `(m.comap f) S = m (f '' S)` pulls outer measures back along functions $f : X \to Y$. | Standard measure theory | `Mathlib.MeasureTheory.Measure.Lebesgue.Basic`: `volume`, `Real.volume_Ico`, `Real.volume_singleton`; `Mathlib.MeasureTheory.OuterMeasure.Operations`: `OuterMeasure.comap`, `OuterMeasure.map`, `OuterMeasure.dirac` |

---

## 3. Exact 1-to-1 Verification Map (`M1`–`M10`)

Every declaration below lives in `MathlibEven/V4/CaratheodorySplitDefectMetric.lean` (`1,996` lines), compiles cleanly under `lake build MathlibEven` (`7,197` jobs, `0` errors, `0` warnings), and is axiom-audited in `VerifyV4_28_2.lean` (`67 / 67` declarations strictly $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$).

| Req | Lean 4 Declarations (`CaratheodorySplitDefectMetric.*`) | Exact Line Ranges | Verified Result | Provenance |
| :---: | :--- | :---: | :--- | :---: |
| **M1** | `caratheodoryDefect_basic_properties`, `caratheodoryDefect_eq_zero_iff`, `caratheodoryDefect_compl`, `splitDefect_symmDiff_caratheodory`, `caratheodoryDefect_symmDiff_caratheodory` | `L142–L144`, `L147–L176`, `L177–L210`, `L211–L232` | Bounds $0 \le \Delta_m(E) \le m(X)$, zero-set characterization $\Delta_m(E) = 0 \iff m.\mathrm{IsCaratheodory}(E)$, complement symmetry $\Delta_m(E^c) = \Delta_m(E)$, exact pointwise-in-$A$ invariance $\delta_m(A; E \triangle M) = \delta_m(A; E)$, and global invariance $\Delta_m(E \triangle M) = \Delta_m(E)$. | `[Lean-Verified]` |
| **M2** | `caratheodoryDefect_union_le`, `caratheodoryDefect_inter_le`, `caratheodoryDefect_iUnion_le`, `caratheodoryDefect_iInter_le` | `L235–L255`, `L258–L269`, `L300–L354`, `L355–L373` | Quantitative Carathéodory $\sigma$-algebra theorem: binary and countable $1$-subadditivity $\Delta_m(\bigcup_n E_n) \le \sum_n \Delta_m(E_n)$ and $\Delta_m(\bigcap_n E_n) \le \sum_n \Delta_m(E_n)$. | `[Lean-Verified]` |
| **M3** | `caratheodoryDefect_asymmetric_quasi_triangle` | `L415–L451` | Sharp asymmetric quasi-triangle inequality $\Delta_m(E \triangle F) \le \Delta_m(E) + \Delta_m(F) + \min(\Delta_m(E), \Delta_m(F)) \le \frac{3}{2}(\Delta_m(E) + \Delta_m(F))$. | `[Lean-Verified]` |
| **M4** | `caratheodoryDefect_symmDiff_le_of_empty_venn_region`, `caratheodoryDefect_symmDiff_le_of_card_le_three` | `L452–L501`, `L502–L544` | Exact three-Venn-region collapse ($E \cap F = \emptyset \lor E \setminus F = \emptyset \lor F \setminus E = \emptyset \lor (E \cup F)^c = \emptyset$) and $|X| \le 3$ collapse to $K = 1$. | `[Lean-Verified]` |
| **M5** | `measure_toOuterMeasure_isSubmodular`, `splitDefect_mono_of_isSubmodular`, `caratheodoryDefect_eq_global_cut_of_isSubmodular`, `caratheodoryDefect_measure_eq_outer_sub_inner`, `caratheodoryDefect_symmDiff_le_of_isSubmodular`, `submodularPseudoMetricSpace`, `submodularQuotientMetricSpace` | `L550–L565`, `L568–L621`, `L629–L674`, `L708–L735` | Every `μ.toOuterMeasure` is submodular; for any submodular finite outer measure, $A \mapsto \delta_m(A; E)$ is monotone, $\Delta_m(E) = m(E) + m(E^c) - m(X)$ ($= \mu^*(E) - \mu_*(E)$ for measures), exact $K = 1$ triangle inequality, and native Mathlib4 `PseudoMetricSpace` & quotient `MetricSpace`. | `[Lean-Verified]` |
| **M6** | `one_add_two_mul_rpow_le`, `concave_barrier_log3_2` | `L769–L912`, `L913–L943` | Real-analytic concave-barrier lemma via `HasDerivAt` and mean-value monotonicity: $(a + 2b)^p \le a^p + b^p$ for all $0 < p \le \log 2 / \log 3$ and $0 \le b \le a$. | `[Lean-Verified]` |
| **M7** | `snowflakeDist_triangle`, `snowflakePseudoMetricSpace`, `snowflakeQuotientMetricSpace` | `L949–L977`, `L979–L991`, `L993–L1013` | Universal direct-power snowflake `PseudoMetricSpace (Set X)` and quotient `MetricSpace (Quotient (caratheodoryRel m))` with $d(E, F) = \Delta_m(E \triangle F)^p$ for every finite outer measure and every $0 < p \le \log 2 / \log 3$. | `[Lean-Verified]` |
| **M8** | `asymmetric_cone_attainability_fin4`, `nonatomic_interval_four_sup_witness`, `snowflakeDist_triangle_fails_above_log3_2` | `L1460–L1560`, `L1675–L1964`, `L1965–L1992` | Complete asymmetric cone attainability $(d_E, d_F, d_E + 2 d_F)$ on `Fin 4` for all $0 < d_F \le d_E$; nonatomic 4-measure supremum realization on $[0, 4)$ ($m(\{x\}) = 0$, $\Delta = (1, 1, 3)$); strict triangle failure on both witnesses for every $p > \log 2 / \log 3$. | `[Lean-Verified]` |
| **M9** | `caratheodoryDefect_smul`, `caratheodoryDefect_add_le`, `caratheodoryDefect_directSum`, `caratheodoryDefect_comap_le`, `caratheodoryDefect_comap_eq_of_surjective` | `L1039–L1078`, `L1085–L1130`, `L1145–L1169` | Positive homogeneity $\Delta_{c \cdot m}(E) = c\,\Delta_m(E)$, sum subadditivity, exact direct-sum additivity on $X \oplus Y$, and `comap` pullback inequality with equality for surjective maps. | `[Lean-Verified]` |
| **M10** | `VerifyV4_28_2.lean` & full build/hygiene compliance | `VerifyV4_28_2.lean` (`L1–L76`) | `lake build MathlibEven` (`7,197` jobs, `0` errors, `0` warnings, `0` `maxHeartbeats`), `67/67` audited axioms clean, `0` dead defs, `0` forbidden tokens, `0` CJK, `0` path leaks, `README.md` synced. | `[Lean-Verified]` |

---

## 4. Mandatory Prior-Art Attribution & Strict Stripped-Domain Cuts (`[Cited-Verified]`)

1. **Carathéodory Measurability (`28A12`)**:
   - **C. Carathéodory (1914)**, *"Über das lineare Maß von Punktmengen — eine Verallgemeinerung des Längenbegriffs"*, *Nachrichten von der Gesellschaft der Wissenschaften zu Göttingen, Mathematisch-Physikalische Klasse*, 404–426 `[Cited-Verified]`.
   - **Strict Cut**: Carathéodory's qualitative measurability criterion `OuterMeasure.IsCaratheodory` and closure of the Carathéodory $\sigma$-algebra are classical and already formalized in `Mathlib.MeasureTheory.OuterMeasure.Caratheodory`. They correspond exclusively to the zero slice $\Delta_m(E) = 0$; our contribution develops the quantitative split-defect geometry on the entire non-measurable complement $\Delta_m(E) > 0$.
2. **Fréchet–Nikodym Measure-Ring Metric (`28A12 / 54E35`)**:
   - **P. R. Halmos (1950)**, *Measure Theory*, Van Nostrand, New York, §40 (*Measure rings*) `[Cited-Verified]`.
   - **Strict Cut**: The classical Fréchet–Nikodym pseudometric $d_{\mathrm{FN}}(E, F) = \mu^*(E \triangle F)$ mods out only null sets and trivially satisfies $K = 1$ via monotonicity and subadditivity. By contrast, $d_\Delta(E, F) = \Delta_m(E \triangle F)$ mods out the **entire Carathéodory $\sigma$-algebra** $\mathcal{C}(m)$ and fails monotonicity, creating a genuinely non-trivial $3/2$-vs.-$1$ dichotomy and a sharp $\log_3 2$ snowflake threshold.
3. **Quasi-Metric Chain Metrization (`54E35`)**:
   - **R. A. Macías & C. Segovia (1979)**, *"Lipschitz functions on spaces of homogeneous type"*, *Advances in Mathematics* **33**(3), 257–270 `[Cited-Verified]`.
   - **M. Paluszyński & K. Stempak (2009)**, *"On quasi-metric and metric spaces"*, *Proceedings of the American Mathematical Society* **137**(12), 4307–4312, DOI `10.1090/s0002-9939-09-10058-8` `[Cited-Verified]`.
   - **Strict Cut**: Macías–Segovia and Paluszyński–Stempak construct equivalent metrics on general $K$-quasimetric spaces via infimal chains $\inf \sum d(x_i, x_{i+1})^p$ (which distort distances by a multiplicative constant), because a direct power $d^p$ fails for every $p > 0$ on generic symmetric $K$-quasimetrics ($K > 1$). Our theorems `M3`, `M6`, and `M7` prove that Carathéodory split-defect distances satisfy the strictly stronger asymmetric inequality $a + 2b$, enabling **exact, chain-free direct-power metrization** $d_\Delta^p$ up to the sharp exponent $p^* = \log_3 2$ (`M8`).

---

## 5. Explicit Non-Claims & Open Frontier

- **Completeness of `(Quotient (caratheodoryRel m), d_Δ^p)` (`[Not Formalized in This Repository — External Counterexample]`)**: *(v5.1 Erratum: Previously mislabeled `[Open-Problem]`. An external counterexample originally proposed by an external contributor — the irrational-rotation submodular outer measure $m(A)=\lambda^*(A)+\lambda^*(A\cup T^{-1}A)$ on the circle $S^1$, together with Cantor-space bit-flip `cantorSubmodularOM` and tail-$\sigma$-algebra variants — shows that the quotient $(\mathcal{P}(X)/\!\sim, d_\Delta^p)$ need not be complete; **not yet formalized in this repository**.)* We construct native Mathlib4 `MetricSpace` structures for both submodular outer measures (`p = 1`, `M5`) and general finite outer measures (`0 < p ≤ log 2 / log 3`, `M7`), without claiming Cauchy completeness.
- **Exact Classification of $K = 1$ Outer Measures**: Submodularity (`M5`) is a clean structural sufficient condition for $K = 1$, and `|X| ≤ 3` (`M4`) is a cardinality sufficient condition; characterizing the exact necessary and sufficient condition on a general finite outer measure $m$ for $d_\Delta$ to satisfy the $K = 1$ triangle inequality is not established in this module.

---

## 6. Verification & Build Audit

- **Full Library Build**: `lake build MathlibEven` — **PASS** (`7,197` jobs, `0` errors, `0` warnings, `0` `maxHeartbeats`).
- **Axiom Audit**: `lake env lean VerifyV4_28_2.lean` — **PASS** (`67 / 67` declarations strictly $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$; zero `sorryAx`, zero `Lean.ofReduceBool`).
- **Static Hygiene**: `0` `sorry` / `admit` / `native_decide` / custom `axiom` / `unsafe` / `partial def`; `0` dead definitions; `0` CJK characters; `0` local home-directory path leaks.

---

## 7. Originality Input Packet (For Stage-3 Independent Review)

- **Core Hypotheses**: A finite outer measure `m : MeasureTheory.OuterMeasure X` (`m Set.univ ≠ ⊤`) on an arbitrary type `X`, with specialized theorems for submodular outer measures (`IsSubmodular m`, proved automatically for every `μ.toOuterMeasure`), three-Venn-region / `|X| ≤ 3` configurations, finite `Fin 4` witnesses, and nonatomic Lebesgue-density suprema on `[0, 4)`.
- **Principal Conclusions**:
  1. Complete quantitative Carathéodory split-defect calculus (`M1`) and countable $1$-subadditive $\sigma$-algebra theorem (`M2`).
  2. Sharp asymmetric quasi-triangle inequality $\Delta_m(E \triangle F) \le \Delta_m(E) + \Delta_m(F) + \min(\Delta_m(E), \Delta_m(F)) \le \frac{3}{2}(\Delta_m(E) + \Delta_m(F))$ (`M3`) and exact three-Venn-region / $|X| \le 3$ collapse (`M4`).
  3. Submodular global-cut collapse ($\Delta_m(E) = m(E) + m(E^c) - m(X) = \mu^*(E) - \mu_*(E)$) and native Mathlib4 `PseudoMetricSpace` / quotient `MetricSpace` at $K = 1$ (`M5`).
  4. Real-analytic concave-barrier inequality $(a + 2b)^p \le a^p + b^p$ for $0 < p \le \log_3 2$ (`M6`), yielding universal direct-power snowflake `PseudoMetricSpace` / quotient `MetricSpace` (`M7`).
  5. Complete asymmetric cone attainability on `Fin 4`, nonatomic $[0, 4)$ 4-measure supremum realization, and sharp triangle-inequality failure for every $p > \log_3 2$ (`M8`), plus full structural functoriality (`M9`).
- **Core Proof Ideas & Key Lemmas**:
  - Pointwise 4-term identity splitting $A \cap (E \triangle M)$ and $A \setminus (E \triangle M)$ by $M \in \mathcal{C}(m)$ yields exact test-set invariance $\delta_m(A; E \triangle M) = \delta_m(A; E)$ (`splitDefect_symmDiff_caratheodory`).
  - Telescoping disjoint partial-union pieces $D_n = (A \setminus \bigcup_{k < n} E_k) \cap E_n$ (`telescoping_partial_union_bound`) yields exact countable $1$-subadditivity without $\varepsilon$-approximations (`caratheodoryDefect_iUnion_le`).
  - Applying submodularity to $(E \cup F^c, E^c \cup F)$, $(E, F^c)$, and $(E^c, F)$ cancels intermediate unions to prove $m(X) + m((E \triangle F)^c) + m(E \triangle F) \le m(E) + m(E^c) + m(F) + m(F^c)$ in 4 steps (`caratheodoryDefect_symmDiff_le_of_isSubmodular`).
  - Unimodal derivative sign analysis on $f(t) = 1 + t^p - (1 + 2t)^p$ via `HasDerivAt` and `monotoneOn_of_deriv_nonneg` / `antitoneOn_of_deriv_nonpos` on $[0, t_0]$ and $[t_0, 1]$ proves $(a + 2b)^p \le a^p + b^p$ cleanly without second-derivative machinery (`one_add_two_mul_rpow_le`).
  - A single 4-line LP inequality on $[0, 1]^4$ (`four_weight_split_le_one`) simultaneously establishes both the `Fin 4` base witness and the nonatomic $[0, 4)$ 4-measure supremum witness across arbitrary (including non-measurable) test sets $A \subseteq \mathbb{R}$, while linear combination $(d_E - d_F) m_{\mathrm{edge}} + d_F m_4$ sweeps the entire asymmetric cone $0 < d_F \le d_E$ via `M9`.
- **Self-Checked Mathlib4 Overlap Notes**: Mathlib4 (`v4.37.0-rc1`) provides `OuterMeasure`, `OuterMeasure.IsCaratheodory`, `OuterMeasure.dirac`, `OuterMeasure.map`/`comap`, `toMeasurable`, `volume`, `PseudoMetricSpace`/`MetricSpace`, and `monotoneOn_of_deriv_nonneg`, all reused directly; Mathlib4 contains **no** quantitative Carathéodory split defect, **no** submodular global-cut collapse, **no** asymmetric $a + 2b$ quasi-triangle law, and **no** direct-power $\log_3 2$ snowflake metrization on $\mathcal{P}(X) / \mathcal{C}(m)$.
