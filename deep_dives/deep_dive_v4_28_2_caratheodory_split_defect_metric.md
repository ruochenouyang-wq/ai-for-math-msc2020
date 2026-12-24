# Deep Dive (v5.1): Quantitative Carathéodory Split-Defect Quasi-Pseudometrics on Outer Measure Spaces — Exact Asymmetric Bound, Submodular Global-Cut Collapse, Nonatomic Realization, Sharp $\log_3 2$ Snowflake Metrization, and Completeness Class-Level Separation (`28A12 → 54E35`)

> [!WARNING]
> **v5.1 Independent Audit Status & Errata Notice (`2026-12-23`) — Case `28-2` (`28A12 → 54E35`)**
> - **Current Audit Tier / Status**: **Tier 2 (Locked Conditional — U-Check & Remediation Pending)** *(All tiers are conditional on formal and documentation remediation; legacy `v4.0` review reports and self-ratings have been retired and removed from this repository.)*
> - **Audit Summary & Known Errata**: **v5.1 errata**: `Tier 1` explicitly ruled out; synced at `3,220` LOC / `93/93` `VerifyV4` including `M10` (`CompleteSpace` for finite measure-induced outer measures vs. `¬ CompleteSpace` for `cantorSubmodularOM` on `ℕ → Bool`); **external attribution (R5 #3)**: the incomplete quotient counterexample for $(\mathcal{P}(X)/\!\sim, d_\Delta^p)$ was originally proposed by **an external contributor** (the irrational-rotation submodular outer measure $m(A)=\lambda^*(A)+\lambda^*(A\cup T^{-1}A)$ on $S^1$), formalized here via the Cantor-space bit-flip analogue `cantorSubmodularOM` and not claimed as a project discovery; Lovász (2023) / Cobzaş (2018) / Paluszyński–Stempak citation fixes applied in note; `M5a` submodularity is textbook (Denneberg 1994 / Huber–Strassen); Conditional Tier 2 rests on direct power metrization (`M3+M6→M7`) subject to pending U-checks & remaining correctness fixes (`A-07` `d_FN` contrast). **Prior art**: Carathéodory (1914), Frink (1937), Halmos (1950), Macías–Segovia (1979), Denneberg (1994), Schroeder (2006), Paluszyński–Stempak (2009), Kirk–Shahzad (2014), Cobzaş (2018), Lovász (2023). **Formalized scope**: Carathéodory split defect $\Delta_m$, asymmetric quasi-triangle inequality, chain-free power metrization for $0<p\le\log_3 2$, and `M10` completeness separation.

- **Campaign Slot**: `P4-04` (Case `28-2`, Even Track — v5.1 Rule L Remediation)
- **Primary → Target MSC2020 Bridge**: `28A12` (Contents, measures, outer measures, capacities) → `54E35` (Metric spaces, metrizability)
- **Lean 4 / Mathlib4 Module**: `MathlibEven/V4/CaratheodorySplitDefectMetric.lean` (`3,214` lines, `89` public + `8` private `theorem`/`lemma` declarations, `25` definitions, `0` dead definitions)
- **Standalone Axiom Audit**: `VerifyV4_28_2.lean` (`102` lines, `93 / 93` declarations audited: all `89` public theorems/lemmas plus all `4` native Mathlib4 `PseudoMetricSpace`/`MetricSpace` constructions; every declaration strictly $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$)
- **Toolchain**: `leanprover/lean4:v4.37.0-rc1` + offline Mathlib `v4.37.0-rc1`
- **Tier**: Tier 2 (Locked Conditional — U-Check & Remediation Pending) (see v5.1 Audit Notice above)

---

## 1. Executive Summary & Core Mathematical Narrative

Given a finite outer measure $m : \mathcal{P}(X) \to [0, \infty)$ (`MeasureTheory.OuterMeasure X` with $m(X) < \infty$), Carathéodory's 1914 criterion declares $E \subseteq X$ measurable iff the split excess
$$\delta_m(A; E) := m(A \cap E) + m(A \setminus E) - m(A) \ge 0$$
vanishes for every test set $A \subseteq X$. Taking the supremum over all test sets defines the **Carathéodory split defect**
$$\Delta_m(E) := \sup_{A \subseteq X} \big(m(A \cap E) + m(A \setminus E) - m(A)\big) \in [0, m(X)]$$
(`splitDefect`, `caratheodoryDefect`) and the symmetric-difference functional $d_\Delta(E, F) := \Delta_m(E \triangle F)$, which quotients $\mathcal{P}(X)$ by the entire Carathéodory $\sigma$-algebra $\mathcal{C}(m)$ (`caratheodoryRel`, in contrast to the classical Fréchet–Nikodym pseudometric $d_{\mathrm{FN}}(E, F) = m(E \triangle F)$, which quotients by null sets).

We prove in Lean 4 / Mathlib4 (zero `sorry`, zero `native_decide`) the following structural results:

1. **Quantitative Carathéodory Core & Pointwise $\mathcal{C}(m)$-Invariance (`M1`–`M2`)**:
   - `caratheodoryDefect_basic_properties`, `caratheodoryDefect_eq_zero_iff`, `caratheodoryDefect_compl`, `splitDefect_symmDiff_caratheodory`, and `caratheodoryDefect_symmDiff_caratheodory` prove $0 \le \Delta_m(E) \le m(X)$, $\Delta_m(E) = 0 \iff m.\mathrm{IsCaratheodory}(E)$, $\Delta_m(E^c) = \Delta_m(E)$, pointwise invariance $\delta_m(A; E \triangle M) = \delta_m(A; E)$ for every $M \in \mathcal{C}(m)$ and every test set $A$, and global invariance $\Delta_m(E \triangle M) = \Delta_m(E)$ (`M1`).
   - `caratheodoryDefect_union_le`, `caratheodoryDefect_inter_le`, `caratheodoryDefect_iUnion_le`, and `caratheodoryDefect_iInter_le` prove binary and countable $1$-subadditivity $\Delta_m(\bigcup_n E_n) \le \sum_n \Delta_m(E_n)$ and $\Delta_m(\bigcap_n E_n) \le \sum_n \Delta_m(E_n)$ assuming `Summable (fun n => caratheodoryDefect m (E n))` (`M2`).
2. **Sharp Asymmetric Quasi-Triangle Law & Three-Venn-Region Collapse (`M3`–`M4`)**:
   - `caratheodoryDefect_asymmetric_quasi_triangle` proves for every finite outer measure $m$ and all $E, F \subseteq X$:
     $$\Delta_m(E \triangle F) \le \Delta_m(E) + \Delta_m(F) + \min\big(\Delta_m(E), \Delta_m(F)\big) \le \frac{3}{2}\big(\Delta_m(E) + \Delta_m(F)\big)$$
     (`M3`).
   - `caratheodoryDefect_symmDiff_le_of_empty_venn_region` and `caratheodoryDefect_symmDiff_le_of_card_le_three` prove that whenever any of the four Venn regions $E \cap F$, $E \setminus F$, $F \setminus E$, or $(E \cup F)^c$ is empty (in particular on any finite type with `Fintype.card X ≤ 3`), the exact $K = 1$ triangle inequality $\Delta_m(E \triangle F) \le \Delta_m(E) + \Delta_m(F)$ holds unconditionally (`M4`).
3. **Submodular Global-Cut Collapse & $K = 1$ Sufficiency (`M5`)**:
   - `measure_toOuterMeasure_isSubmodular` formalizes the classical textbook fact that every measure-induced outer measure $\mu.\mathrm{toOuterMeasure}$ is strongly subadditive (`IsSubmodular`) on all subsets $A, B \subseteq X$, via Mathlib's `toMeasurable` and `measure_union_add_inter`.
   - For any finite submodular outer measure $m$, `splitDefect_mono_of_isSubmodular`, `caratheodoryDefect_eq_global_cut_of_isSubmodular`, `caratheodoryDefect_measure_eq_outer_sub_inner`, and `caratheodoryDefect_symmDiff_le_of_isSubmodular` prove that $A \mapsto \delta_m(A; E)$ is monotone, $\Delta_m(E) = m(E) + m(E^c) - m(X)$ (collapsing to $\mu^*(E) - \mu_*(E)$ for finite measures), and $\Delta_m(E \triangle F) \le \Delta_m(E) + \Delta_m(F)$, inducing native Mathlib4 `submodularPseudoMetricSpace` and `submodularQuotientMetricSpace` instances at $p = 1$.
4. **Why Asymmetric $a + 2b$ Unlocks Direct Power Metrization at $p^* = \log_3 2$ (`M6`–`M7`, `M10`)**:
   - **Lean-Verified Contrast with Generic Symmetric $K$-Quasimetrics (`symmetric_quasimetric_no_direct_power_metric`)**: For every $K > 1$ (in particular $K = 3/2$) and every $p > 0$, there exists a symmetric $K$-quasimetric $d$ on `Fin 3` ($d(x, x) = 0$, $d(x, y) = d(y, x) \ge 0$, $d(x, z) \le K(d(x, y) + d(y, z))$) whose direct power $d^p$ strictly violates the triangle inequality: $d(0, 2)^p > d(0, 1)^p + d(1, 2)^p$.
   - Because $\Delta_m$ satisfies the stronger asymmetric law $d_\Delta(x, z) \le a + 2b$ ($a = \max \ge b = \min \ge 0$), `one_add_two_mul_rpow_le` and `concave_barrier_log3_2` prove via `HasDerivAt` and mean-value monotonicity on $[0, t_0]$ and $[t_0, 1]$ around the split point $t_0 := \min(1/(2^{1/(1-p)} - 2), 1)$ that
     $$(a + 2b)^p \le a^p + b^p \qquad \forall\, 0 < p \le \frac{\log 2}{\log 3},\; 0 \le b \le a$$
     (`M6`).
   - Consequently, `snowflakeDist_triangle`, `snowflakePseudoMetricSpace`, and `snowflakeQuotientMetricSpace` directly induce native Mathlib4 `PseudoMetricSpace (Set X)` and `MetricSpace (Quotient (caratheodoryRel m))` instances with distance `d(E, F) = (Δ_m(E △ F))^p` for every finite outer measure $m$ and every $0 < p \le \log_3 2$, with zero infimal-chain distortion (`M7`).
5. **Asymmetric Cone Attainability, Nonatomic $[0, 4)$ Realization, & Sharp Failure Above $\log_3 2$ (`M8`)**:
   - `asymmetric_cone_attainability_fin4` proves that on `Fin 4`, the linear combination $m_{d_E, d_F} = (d_E - d_F)\cdot(\delta_1 \vee \delta_3) + d_F \cdot m_4$ attains every triple $(d_E, d_F, d_E + 2 d_F)$ with $0 \le d_F \le d_E$ (`M8a`).
   - `nonatomic_interval_four_sup_witness` constructs the 4-measure supremum $m_{\mathrm{nonat}} = \bigvee_{i=0}^{3} \nu_i^*$ on $[0, 4) \subset \mathbb{R}$, proving $m_{\mathrm{nonat}}(\{x\}) = 0$ for all $x \in \mathbb{R}$ and exact defects $\Delta([0, 2)) = 1$, $\Delta([0, 1) \cup [2, 3)) = 1$, and $\Delta([1, 3)) = 3$ (`M8b`).
   - `snowflakeDist_triangle_fails_above_log3_2` proves that for every $p > \log 2 / \log 3$, `snowflakeDist m p` strictly violates the triangle inequality on both `witnessFin4Base` and `nonatomicFourSup` (`M8c`).
6. **Structural Functoriality (`M9`)**:
   - `caratheodoryDefect_smul`, `caratheodoryDefect_add_le`, `caratheodoryDefect_directSum`, `caratheodoryDefect_comap_le`, and `caratheodoryDefect_comap_eq_of_surjective` establish positive homogeneity $\Delta_{c \cdot m}(E) = c\,\Delta_m(E)$, sum subadditivity $\Delta_{m_1 + m_2}(E) \le \Delta_{m_1}(E) + \Delta_{m_2}(E)$, exact direct-sum additivity on $X \oplus Y$, and `comap` pullback inequality with equality when $f$ is surjective.
7. **Regularity Separation for Cauchy Completeness of `Quotient (caratheodoryRel m)` (`M10`, v5.1 Addition)**:
   - **Positive side (`measure_toOuterMeasure_quotient_complete`, `measure_toOuterMeasure_snowflake_quotient_complete`)**: For **every** measurable space $X$ and **every** finite measure $\mu : \mathrm{Measure}\; X$, the quotient metric space `Quotient (caratheodoryRel μ.toOuterMeasure)` is a genuine Mathlib4 `CompleteSpace` — both under `submodularQuotientMetricSpace` ($p = 1$) and under `snowflakeQuotientMetricSpace` for every $0 < p \le \log 2 / \log 3$.
   - **Negative side — External Provenance & Formalization (`cantorSubmodularOM`, `cantor_cylinder_approx`, `cantor_parity_cauchy_and_no_limit`, `submodular_quotient_not_complete`, `cantorSubmodularOM_not_measure_induced`)**: *(Attribution: the incomplete quotient counterexample for $(\mathcal{P}(X)/\!\sim, d_\Delta^p)$ was originally proposed by **an external contributor** via the irrational-rotation submodular outer measure $m(A)=\lambda^*(A)+\lambda^*(A\cup T^{-1}A)$ on $S^1$; below is a Lean 4 formalization of the Cantor-space bit-flip analogue.)* On Cantor space $\mathbb{N} \to \mathrm{Bool}$ with fair Bernoulli product measure `fairCoinMeasure = Measure.infinitePi (fun _ => fairBit)`, coordinate-$k$ bit flips `flipBit k`, and orbit-symmetrized outer measures `flipOuterMeasure k A := fairCoinMeasure (A ∪ flipBit k '' A)`, the finite submodular outer measure
     $$m(A) := \mu(A) + \sum_{k=0}^{\infty} 2^{-(k+1)} \nu_k(A)$$
     (`cantorSubmodularOM`, proved finite in `cantorSubmodularOM_ne_top`, submodular in `cantorSubmodularOM_isSubmodular`, and non-measure-induced in `cantorSubmodularOM_not_measure_induced`) has a parity-cylinder Cauchy sequence (`paritySet n`) admitting **no** limit in `Quotient (caratheodoryRel cantorSubmodularOM)`. Thus `submodular_quotient_not_complete` proves `¬ CompleteSpace` for BOTH `submodularQuotientMetricSpace` ($p = 1$) AND `snowflakeQuotientMetricSpace` for every $0 < p \le \log 2 / \log 3$.

---

## 2. Beginner-Friendly Glossary & Mathlib4 Entry Points

| Concept | Plain-Language Meaning | Literature Entry Point | Mathlib4 / Module Entry Point |
| :--- | :--- | :--- | :--- |
| **Outer Measure & Carathéodory Measurability** | A set function $m : \mathcal{P}(X) \to [0, \infty]$ with $m(\emptyset) = 0$, monotonicity, and countable subadditivity; $E$ is Carathéodory-measurable if $m(A) = m(A \cap E) + m(A \setminus E)$ for every $A$. | Carathéodory (1914), *Nachr. Ges. Wiss. Göttingen*, 404–426 | `Mathlib.MeasureTheory.OuterMeasure.Caratheodory`: `OuterMeasure`, `OuterMeasure.IsCaratheodory`, `isCaratheodory_iff_le'` |
| **Carathéodory Split Defect $\Delta_m(E)$** | The worst-case additive excess $\sup_A (m(A \cap E) + m(A \setminus E) - m(A))$; vanishes iff $E$ is Carathéodory-measurable. | Quantitative lift of Carathéodory (1914) | `splitDefect`, `caratheodoryDefect`, `caratheodoryDefect_eq_zero_iff` |
| **Symmetric Difference & Fréchet–Nikodym Metric** | $E \triangle F = (E \setminus F) \cup (F \setminus E)$; classically $d_{\mathrm{FN}}(E, F) = \mu(E \triangle F)$ mods out null sets, whereas $d_\Delta(E, F) = \Delta_m(E \triangle F)$ mods out $\mathcal{C}(m)$. | Halmos (1950), *Measure Theory*, §40 | `Mathlib.MeasureTheory.Measure.MeasuredSets`; `symmDiff`, `caratheodoryRel`, `Quotient (caratheodoryRel m)` |
| **Submodular (Strongly Subadditive) Outer Measure** | An outer measure satisfying $m(A \cup B) + m(A \cap B) \le m(A) + m(B)$ for all $A, B \subseteq X$; holds automatically for every measure-induced $\mu^*$. | Lovász (2023), `arXiv:2302.04704v2`; O'Brien & Vervaat (1994) | `Mathlib.MeasureTheory.Measure.Basic`: `toMeasurable`, `measure_union_add_inter`; `IsSubmodular`, `measure_toOuterMeasure_isSubmodular` |
| **Snowflake Metrization $d^p$ & $b$-Metric Lineage** | Generic symmetric $K$-quasimetrics ($K > 1$) admit no direct-power metric $d^p$ and require infimal chains; our asymmetric $a + 2b$ law admits chain-free direct powers $d_\Delta^p$ for $0 < p \le \log_3 2$. | Frink (1937); Macías & Segovia (1979); Schroeder (2006); Paluszyński & Stempak (2009); Cobzaş (2018), `arXiv:1802.02722` | `Mathlib.Topology.MetricSpace.Defs`; `symmetric_quasimetric_no_direct_power_metric`, `concave_barrier_log3_2`, `snowflakeQuotientMetricSpace` |
| **Cauchy Completeness & Cantor Product Measure** | Every Cauchy sequence in a metric space converges (`CompleteSpace`); holds for all finite measure-induced $\mu^*$ (`M10a`), fails for `cantorSubmodularOM` on `ℕ → Bool` (`M10b`). | Halmos (1950), §13 Theorem D (cylinder approximation) | `Mathlib.Topology.MetricSpace.Cauchy`, `Mathlib.Probability.ProductMeasure` (`Measure.infinitePi`); `measure_toOuterMeasure_quotient_complete`, `submodular_quotient_not_complete` |

---

## 3. Exact 1-to-1 Verification Map (`M1`–`M10`)

Every declaration below lives in `MathlibEven/V4/CaratheodorySplitDefectMetric.lean` (`3,214` lines), compiles cleanly under `lake build MathlibEven` (`0` errors, `0` warnings), and is axiom-audited in `VerifyV4_28_2.lean` (`93 / 93` declarations strictly $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$).

| Req | Lean 4 Declarations (`CaratheodorySplitDefectMetric.*`) | Exact Line Ranges | Verified Result | Provenance |
| :---: | :--- | :---: | :--- | :---: |
| **M1** | `caratheodoryDefect_compl`, `caratheodoryDefect_eq_zero_iff`, `splitDefect_symmDiff_caratheodory`, `caratheodoryDefect_symmDiff_caratheodory`, `caratheodoryDefect_basic_properties` | `L152–L154`, `L157–L183`, `L187–L211`, `L214–L217`, `L221–L232` | Bounds $0 \le \Delta_m(E) \le m(X)$, zero-set characterization $\Delta_m(E) = 0 \iff m.\mathrm{IsCaratheodory}(E)$, complement symmetry, pointwise-in-$A$ and global $\mathcal{C}(m)$-invariance. | `[L]` |
| **M2** | `caratheodoryDefect_union_le`, `caratheodoryDefect_inter_le`, `caratheodoryDefect_iUnion_le`, `caratheodoryDefect_iInter_le` | `L245–L265`, `L268–L275`, `L310–L360`, `L365–L373` | Binary and countable $1$-subadditivity $\Delta_m(\bigcup_n E_n) \le \sum_n \Delta_m(E_n)$ and $\Delta_m(\bigcap_n E_n) \le \sum_n \Delta_m(E_n)$ assuming `Summable (fun n => caratheodoryDefect m (E n))`. | `[L]` |
| **M3** | `caratheodoryDefect_asymmetric_quasi_triangle` | `L425–L446` | Sharp asymmetric quasi-triangle inequality $\Delta_m(E \triangle F) \le \Delta_m(E) + \Delta_m(F) + \min(\Delta_m(E), \Delta_m(F)) \le \frac{3}{2}(\Delta_m(E) + \Delta_m(F))$. | `[L]` |
| **M4** | `caratheodoryDefect_symmDiff_le_of_empty_venn_region`, `caratheodoryDefect_symmDiff_le_of_card_le_three` | `L462–L507`, `L512–L541` | Exact three-Venn-region collapse and `Fintype.card X ≤ 3` collapse to $K = 1$. | `[L]` |
| **M5** | `measure_toOuterMeasure_isSubmodular`, `splitDefect_mono_of_isSubmodular`, `caratheodoryDefect_eq_global_cut_of_isSubmodular`, `caratheodoryDefect_measure_eq_outer_sub_inner`, `caratheodoryDefect_symmDiff_le_of_isSubmodular`, `submodularPseudoMetricSpace`, `submodularQuotientMetricSpace` | `L560–L575`, `L578–L618`, `L622–L631`, `L639–L648`, `L652–L684`, `L718–L725`, `L730–L745` | Classical submodularity of `μ.toOuterMeasure`; for any finite submodular outer measure: monotonicity of `splitDefect`, global-cut collapse $\Delta_m(E) = m(E) + m(E^c) - m(X) = \mu^*(E) - \mu_*(E)$, $K = 1$ triangle law, native `PseudoMetricSpace` & quotient `MetricSpace`. | `[L]` |
| **M6** | `one_add_two_mul_rpow_le`, `concave_barrier_log3_2` | `L779–L918`, `L923–L942` | Real-analytic concave-barrier inequality $(a + 2b)^p \le a^p + b^p$ for all $0 < p \le \log 2 / \log 3$ and $0 \le b \le a$. | `[L]` |
| **M7** | `snowflakeDist_triangle`, `snowflakePseudoMetricSpace`, `snowflakeQuotientMetricSpace` | `L959–L982`, `L989–L997`, `L1003–L1023` | Universal chain-free direct-power snowflake `PseudoMetricSpace (Set X)` and quotient `MetricSpace (Quotient (caratheodoryRel m))` for all $0 < p \le \log 2 / \log 3$. | `[L]` |
| **M8** | `asymmetric_cone_attainability_fin4`, `nonatomic_interval_four_sup_witness`, `snowflakeDist_triangle_fails_above_log3_2` | `L1470–L1570`, `L1685–L1970`, `L1975–L2002` | Asymmetric cone attainability $(d_E, d_F, d_E + 2 d_F)$ on `Fin 4` ($0 \le d_F \le d_E$); nonatomic $[0, 4)$ 4-measure supremum witness ($m(\{x\}) = 0$, $\Delta = (1, 1, 3)$); strict triangle failure for every $p > \log 2 / \log 3$. | `[L]` |
| **M9** | `caratheodoryDefect_smul`, `caratheodoryDefect_add_le`, `caratheodoryDefect_directSum`, `caratheodoryDefect_comap_le`, `caratheodoryDefect_comap_eq_of_surjective` | `L1049–L1070`, `L1074–L1085`, `L1095–L1140`, `L1155–L1160`, `L1162–L1172` | Positive homogeneity, sum subadditivity, direct-sum additivity on $X \oplus Y$, and `comap` pullback inequality with surjective equality. | `[L]` |
| **M10** | `symmetric_quasimetric_no_direct_power_metric`, `measure_toOuterMeasure_quotient_complete`, `measure_toOuterMeasure_snowflake_quotient_complete`, `cantorSubmodularOM_isSubmodular`, `cantorSubmodularOM_defect_eq`, `cantor_cylinder_approx`, `cantor_parity_cauchy_and_no_limit`, `submodular_quotient_not_complete`, `cantorSubmodularOM_not_measure_induced` | `L2018–L2056`, `L2160–L2263`, `L2269–L2321`, `L2480–L2513`, `L2518–L2589`, `L2694–L2807`, `L2812–L3096`, `L3103–L3191`, `L3196–L3208` | Generic symmetric $K$-quasimetric direct-power impossibility ($K > 1, p > 0$); Cauchy completeness class-level separation: `CompleteSpace` for every finite measure-induced `μ.toOuterMeasure` ($p = 1$ and $0 < p \le \log_3 2$), vs. `¬ CompleteSpace` for the finite submodular non-measure-induced `cantorSubmodularOM` on `ℕ → Bool` ($p = 1$ and all $0 < p \le \log_3 2$). | `[L]` |

---

## 4. Literature Attribution & Prior-Art Boundaries

1. **Carathéodory Measurability (`28A12`)**:
   - **C. Carathéodory (1914)**, *"Über das lineare Maß von Punktmengen — eine Verallgemeinerung des Längenbegriffs"*, *Nachrichten von der Gesellschaft der Wissenschaften zu Göttingen, Mathematisch-Physikalische Klasse*, 404–426.
   - **Boundary**: Carathéodory's qualitative criterion `OuterMeasure.IsCaratheodory` and $\sigma$-algebra closure correspond to the zero slice $\Delta_m(E) = 0$; `M1` is a direct quantitative lift, `M2` lifts telescoping closure quantitatively to $\Delta_m > 0$, and `M3`–`M8`, `M10` analyze the quantitative geometry on the quotient $\mathcal{P}(X)/\mathcal{C}(m)$.
2. **Fréchet–Nikodym Measure-Ring Metric & Cylinder Approximation (`28A12 / 54E35`)**:
   - **P. R. Halmos (1950)**, *Measure Theory*, Van Nostrand, New York, §13 Theorem D & §40 (*Measure rings*).
   - **Boundary**: The Fréchet–Nikodym pseudometric $d_{\mathrm{FN}}(E, F) = \mu^*(E \triangle F)$ mods out null sets (already formalized in Mathlib's `Mathlib.MeasureTheory.Measure.MeasuredSets`), whereas $d_\Delta(E, F) = \Delta_m(E \triangle F)$ mods out the entire Carathéodory $\sigma$-algebra $\mathcal{C}(m)$.
3. **Submodular (Strongly Subadditive / 2-Alternating) Set Functions & Outer Measures (`28A12`)**:
   - **L. Lovász (2023)**, *"Submodular setfunctions on sigma-algebras"* (`arXiv:2302.04704v2`); **G. L. O'Brien & W. Vervaat (1994)** (capacities and strongly subadditive outer measures); classical Choquet capacity theory.
   - **Explicit Credit & Boundary**: The strong subadditivity of measure-induced outer measures `measure_toOuterMeasure_isSubmodular` (`M5a`) is a classical textbook fact (explicitly NOT claimed as original core), and symmetric submodular cut functions $g(E) = m(E) + m(E^c) - m(X)$ belong to classical submodular function theory.
4. **Quasi-Metric / $b$-Metric Chain Metrization Lineage (`54E35`)**:
   - **A. H. Frink (1937)**, *"Distance functions and the metrization problem"*, *Bull. Amer. Math. Soc.* **43**, 133–142.
   - **R. A. Macías & C. Segovia (1979)**, *"Lipschitz functions on spaces of homogeneous type"*, *Advances in Mathematics* **33**(3), 257–270.
   - **V. Schroeder (2006)**, *"Quasi-metric and metric spaces"*, *Conformal Geometry and Dynamics* **10**, 355–360.
   - **M. Paluszyński & K. Stempak (2009)**, *"On quasi-metric and metric spaces"*, *Proceedings of the American Mathematical Society* **137**(12), 4307–4312, DOI `10.1090/s0002-9939-09-10058-8`.
   - **Ş. Cobzaş (2018)**, *"B-metric spaces and fixed points"* (`arXiv:1802.02722`).
   - **Boundary**: Frink (1937), Macías–Segovia (1979), Schroeder (2006), Paluszyński–Stempak (2009), and Cobzaş (2018) construct equivalent metrics on general symmetric $K$-quasimetric ($b$-metric) spaces via infimal chains $\inf \sum d(x_i, x_{i+1})^p$ (introducing multiplicative distortion), because as formally verified in `symmetric_quasimetric_no_direct_power_metric` (`M10`), no direct power $d^p$ ($p > 0$) can be a metric on generic symmetric $K$-quasimetrics ($K > 1$). Our theorems `M3`, `M6`, and `M7` exploit the asymmetric $a + 2b$ law to obtain chain-free direct-power metrization $d_\Delta^p$ up to the sharp exponent $p^* = \log_3 2$ (`M8`).

---

## 5. Explicit Scope Boundaries & Non-Claims

- **Exact Classification of $K = 1$ Outer Measures**: Submodularity (`M5`) and `Fintype.card X ≤ 3` (`M4`) are Lean-verified sufficient conditions for $\Delta_m(E \triangle F) \le \Delta_m(E) + \Delta_m(F)$. This work neither proves nor refutes a general necessary and sufficient structural characterization of all finite outer measures $m$ whose split-defect functional $d_\Delta$ satisfies the $K = 1$ triangle inequality.
- **Infinite Outer Measures**: All theorems requiring subtraction in $\mathbb{R}$ assume finiteness `m Set.univ ≠ ⊤` (or `[IsFiniteMeasure μ]`); this work neither proves nor refutes extensions to infinite outer measures.

---

## 6. Verification & Build Audit

- **Module Build**: `lake build MathlibEven.V4.CaratheodorySplitDefectMetric` — **PASS** (`0` errors, `0` warnings, `0` `maxHeartbeats`).
- **Axiom Audit**: `lake env lean VerifyV4_28_2.lean` — **PASS** (`93 / 93` declarations strictly $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$; zero `sorryAx`, zero `Lean.ofReduceBool`).
- **Static Hygiene**: `0` `sorry` / `admit` / `native_decide` / custom `axiom` / `unsafe` / `partial def`; `0` dead definitions (across `25` definitions); `0` CJK characters; `0` local home-directory path leaks.

---

## 7. v5.1 Compliance: Author Claim Table, Closest-Known-Theorem Declaration & Mathlib4 Overlap

### 7.1 Author Claim Table

| ID | Claim Summary & Document Location | Provenance | Lean Declaration (`CaratheodorySplitDefectMetric.*`) | Lean Scope |
| :---: | :--- | :---: | :--- | :---: |
| `C1` | Basic bounds, zero-set iff `IsCaratheodory`, complement symmetry, pointwise & global $\mathcal{C}(m)$-invariance (§1, §3 `M1`) | `[L]` | `caratheodoryDefect_compl` (`L152–L154`), `caratheodoryDefect_eq_zero_iff` (`L157–L183`), `splitDefect_symmDiff_caratheodory` (`L187–L211`), `caratheodoryDefect_symmDiff_caratheodory` (`L214–L217`), `caratheodoryDefect_basic_properties` (`L221–L232`) | `Universal` |
| `C2` | Binary & countable $1$-subadditivity for unions and intersections assuming `Summable` (§1, §3 `M2`) | `[L]` | `caratheodoryDefect_union_le` (`L245–L265`), `caratheodoryDefect_inter_le` (`L268–L275`), `caratheodoryDefect_iUnion_le` (`L310–L360`), `caratheodoryDefect_iInter_le` (`L365–L373`) | `Universal` |
| `C3` | Sharp asymmetric quasi-triangle inequality $\Delta_m(E \triangle F) \le \Delta_m(E) + \Delta_m(F) + \min(\Delta_m(E), \Delta_m(F)) \le \frac{3}{2}(\Delta_m(E) + \Delta_m(F))$ (§1, §3 `M3`) | `[L]` | `caratheodoryDefect_asymmetric_quasi_triangle` (`L425–L446`) | `Universal` |
| `C4` | Empty-Venn-region and `Fintype.card X ≤ 3` collapse to $K = 1$ (§1, §3 `M4`) | `[L]` | `caratheodoryDefect_symmDiff_le_of_empty_venn_region` (`L462–L507`), `caratheodoryDefect_symmDiff_le_of_card_le_three` (`L512–L541`) | `Universal` |
| `C5` | Submodularity of `μ.toOuterMeasure` (textbook formalization), global-cut collapse $\Delta_m(E) = m(E) + m(E^c) - m(X) = \mu^*(E) - \mu_*(E)$, $K = 1$ triangle law, native `PseudoMetricSpace` & quotient `MetricSpace` (§1, §3 `M5`) | `[L]` | `measure_toOuterMeasure_isSubmodular` (`L560–L575`), `splitDefect_mono_of_isSubmodular` (`L578–L618`), `caratheodoryDefect_eq_global_cut_of_isSubmodular` (`L622–L631`), `caratheodoryDefect_measure_eq_outer_sub_inner` (`L639–L648`), `caratheodoryDefect_symmDiff_le_of_isSubmodular` (`L652–L684`), `submodularPseudoMetricSpace` (`L718–L725`), `submodularQuotientMetricSpace` (`L730–L745`) | `Universal` |
| `C6` | Real-analytic concave barrier $(a + 2b)^p \le a^p + b^p$ for $0 < p \le \log 2 / \log 3$, $0 \le b \le a$ (§1, §3 `M6`) | `[L]` | `one_add_two_mul_rpow_le` (`L779–L918`), `concave_barrier_log3_2` (`L923–L942`) | `Universal` |
| `C7` | Universal chain-free direct-power snowflake `PseudoMetricSpace` & quotient `MetricSpace` for $0 < p \le \log 2 / \log 3$ (§1, §3 `M7`) | `[L]` | `snowflakeDist_triangle` (`L959–L982`), `snowflakePseudoMetricSpace` (`L989–L997`), `snowflakeQuotientMetricSpace` (`L1003–L1023`) | `Universal` |
| `C8` | Asymmetric cone attainability on `Fin 4` ($0 \le d_F \le d_E$), nonatomic $[0, 4)$ 4-measure supremum realization, and sharp failure for every $p > \log 2 / \log 3$ (§1, §3 `M8`) | `[L]` | `asymmetric_cone_attainability_fin4` (`L1470–L1570`), `nonatomic_interval_four_sup_witness` (`L1685–L1970`), `snowflakeDist_triangle_fails_above_log3_2` (`L1975–L2002`) | `Parametric` / `Single-Instance` |
| `C9` | Functoriality: positive homogeneity, sum subadditivity, direct-sum additivity, `comap` pullback inequality & surjective equality (§1, §3 `M9`) | `[L]` | `caratheodoryDefect_smul` (`L1049–L1070`), `caratheodoryDefect_add_le` (`L1074–L1085`), `caratheodoryDefect_directSum` (`L1095–L1140`), `caratheodoryDefect_comap_le` (`L1155–L1160`), `caratheodoryDefect_comap_eq_of_surjective` (`L1162–L1172`) | `Universal` |
| `C10` | Generic symmetric $K$-quasimetric direct-power impossibility ($K > 1, p > 0$) and completeness class-level separation (`CompleteSpace` for all finite measure-induced `μ.toOuterMeasure` vs. `¬ CompleteSpace` for finite submodular non-measure-induced `cantorSubmodularOM` at $p = 1$ and all $0 < p \le \log_3 2$) (§1, §3 `M10`) | `[L]` | `symmetric_quasimetric_no_direct_power_metric` (`L2018–L2056`), `measure_toOuterMeasure_quotient_complete` (`L2160–L2263`), `measure_toOuterMeasure_snowflake_quotient_complete` (`L2269–L2321`), `cantorSubmodularOM_isSubmodular` (`L2480–L2513`), `cantorSubmodularOM_defect_eq` (`L2518–L2589`), `cantor_cylinder_approx` (`L2694–L2807`), `cantor_parity_cauchy_and_no_limit` (`L2812–L3096`), `submodular_quotient_not_complete` (`L3103–L3191`), `cantorSubmodularOM_not_measure_induced` (`L3196–L3208`) | `Universal` / `Single-Instance` |

### 7.2 Closest-Known-Theorem Declaration & Mathlib4 Overlap

| Claim ID | Closest Known Theorem & Citation | Honest Separation / Overlap Note |
| :---: | :--- | :--- |
| `C1`, `C2`, `C4`, `C9` | Carathéodory (1914) qualitative $\sigma$-algebra closure; Mathlib `OuterMeasure.Caratheodory` | `C1`, `C4`, `C9` are short direct consequences/lifts of the definition; `C2` lifts telescoping closure quantitatively to $\Delta_m > 0$. |
| `C5` | Textbook strong subadditivity of $\mu^*$; Denneberg (1994) / Huber–Strassen / Choquet strongly subadditive capacities (note Lovász `2302.04704v2` studies $\varphi^c$-submodularity) | `measure_toOuterMeasure_isSubmodular` (`M5a`) is classical textbook (not claimed as original core); `M5b` links submodularity to global-cut collapse of $\Delta_m$ and $K = 1$ metrization. |
| `C3`, `C6`, `C7` | Frink (1937); Macías & Segovia (1979); Schroeder (2006); Paluszyński & Stempak (2009); Cobzaş (2018) Thm 1.4 `arXiv:1802.02722` | Generic symmetric $b$-metrics fail direct-power metrization (`symmetric_quasimetric_no_direct_power_metric`) and require infimal chains; `C3` + `C6` → `C7` achieve chain-free direct-power metrization up to $\log_3 2$. |
| `C8` | Non-submodular outer-measure constructions & exponent sharpness | Finite `Fin 4` asymmetric cone ($0 \le d_F \le d_E$) and nonatomic $[0, 4)$ 4-measure supremum realizing $(1, 1, 3)$ across all (including non-measurable) test sets, certifying sharp failure above $\log_3 2$. |
| `C10` | Halmos (1950) §13 Thm D (cylinder approximation) & §40 Fréchet–Nikodym completeness | Formalizes completeness for finite measure-induced $\mu^*$ and the Cantor-space analogue `cantorSubmodularOM` of the incomplete quotient counterexample originally proposed by an external contributor ($S^1$ irrational-rotation outer measure). |

- **Mathlib4 Overlap Notes**: Mathlib4 (`v4.37.0-rc1`) provides `Mathlib.MeasureTheory.OuterMeasure.Caratheodory`, `Mathlib.MeasureTheory.OuterMeasure.Operations`, `Mathlib.MeasureTheory.Measure.MeasuredSets` (`PseudoMetricSpace (MeasuredSets μ)` for the Fréchet–Nikodym pseudometric), `Mathlib.Probability.ProductMeasure` (`Measure.infinitePi`), `Mathlib.Topology.MetricSpace.Cauchy`, and `monotoneOn_of_deriv_nonneg`, all reused directly; Mathlib4 contains no quantitative Carathéodory split defect, asymmetric $a + 2b$ quasi-triangle law, or direct-power $\log_3 2$ snowflake metrization on $\mathcal{P}(X)/\mathcal{C}(m)$.
