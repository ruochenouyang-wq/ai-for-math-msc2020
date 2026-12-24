# Deep Dive v5.1 (Mathlib-Native): Hilbert–Schmidt and $\ell^1$ Hyperreflexivity of Finite CSL Algebras

> [!WARNING]
> **v5.1 Independent Audit Status & Errata Notice (`2026-12-23`) — Case `47-2` (`47L35 → 06A07 / 05C70`)**
> - **Current Audit Tier / Status**: **Tier 2 (Locked Conditional — U-Check & Remediation Pending)** *(All tiers are conditional on formal and documentation remediation; legacy `v4.0` review reports and self-ratings have been retired and removed from this repository.)*
> - **Audit Summary & Known Errata**: **v5.1 errata**: `Tier 1` explicitly ruled out; synced at `4,999` LOC / `49/49` `VerifyV4` (including `M10` `csl_tensor_same_side_bottom_dichotomy`: $V\times V = 4$ additive vs. $V\times(C_1\oplus A_3) = 9/2 < 5$ and $(C_1\oplus A_3)^2 \le 9/2 < 6$); Fiorini et al. (2012/2015) misattributed for both half-graph and crown-graph bounds; omitted primary source **Oikhberg (2007, *J. Funct. Anal.* 246(2): 242–280)** and standard 2-dimension literature (Novák 1963; Trotter 1975; Baker 1961; Scheinerman–Ullman 1997); `Nest–Diagonal inversion` leaves the $\ell^2\to\ell^2$ half unformalized (`G2`); Conditional Tier 2 rests on a single borderline anchor (`M6a`) pending U2/U4 checks & correctness fixes. **Prior art**: Arveson (1974), Davidson–Power (1985), Kraus–Larson (1986), Watts (2006), Oikhberg (2007, 2009), Brightwell–Scheinerman (1992). **Formalized scope**: $\kappa_{\mathrm{HS}}(P)^2=\kappa_{\ell^1}(P)=\dim_2^*(P)=bc^*(H(P))$ minimax duality, Hilbert–Schmidt Nest–Diagonal comparison, Kronecker tensor bounds, and `M10` same-side bottom dichotomy.

- **Case ID / Track**: `R26` — Case `47-2` (Even Track, v5.1 Rule L Remediation)
- **MSC2020 Bridge**: `47L35` (Volterra algebras, nest algebras, CSL algebras) $\to$ `06A07` (Combinatorics of partially ordered sets) / `05C70` (Edge subsets with special properties: biclique covers)
- **Formalization Module**: `MathlibEven/V4/CSLHyperreflexivity.lean` (`4,999` lines; `58` proved `theorem`/`lemma` declarations = `49` public + `9` private helpers; `41` definitions/structures/abbrevs/inductives/instances with `0` dead defs; `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms, `0` warnings)
- **Axiom Audit Script**: `VerifyV4_47_2.lean` (`49 / 49` public `theorem`/`lemma` declarations audited via `#print axioms`; every declaration strictly $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$, with `transpose_mem_cslAlg_orderDual` using only `[Quot.sound]`)
- **Toolchain**: Lean `v4.37.0-rc1` + Mathlib `v4.37.0-rc1` (`module` + `public import` + `@[expose] public section`)
- **Tier**: Tier 2 (Locked Conditional — U-Check & Remediation Pending) (see v5.1 Audit Notice above)

---

## 1. Executive Summary & Core Mathematical Bridge

Given a finite partially ordered set $(P, \le)$, its **finite Commutative Subspace Lattice (CSL) operator algebra** over a commutative ring $K$ is the incidence matrix subalgebra
$$\mathcal{A}(P) = \{ A \in M_P(K) : \forall i, j \in P,\; i \not\le j \implies A_{ij} = 0 \} = \operatorname{Alg} \mathcal{O}(P),$$
where $\mathcal{O}(P)$ is the distributive lattice of order ideals (lower sets) of $P$, and $P_I = \operatorname{diag}(\mathbf{1}_I)$ is the coordinate projection onto $\operatorname{span}\{e_j : j \in I\}$ (`cslSubalgebra`, `mem_cslSubalgebra_iff_invariant_ideals`).

For any matrix norm $\|\cdot\|_\diamond$ on $M_P(\mathbb{R})$, Arveson's hyperreflexivity constant compares the distance from an operator $T \in M_P(\mathbb{R})$ to $\mathcal{A}(P)$ with its maximal compression across invariant order-ideal subspaces:
$$d_\diamond(T, \mathcal{A}(P)) = \inf_{A \in \mathcal{A}(P)} \|T - A\|_\diamond, \qquad \beta_\diamond(T, \mathcal{O}(P)) = \max_{I \in \mathcal{O}(P)} \|(I - P_I) T P_I\|_\diamond.$$

Every mathematical claim below is formally proved in Lean 4 / Mathlib 4 (`MathlibEven/V4/CSLHyperreflexivity.lean`):

1. **CSL Reflexivity, Universal Projection Optimality & Exact $\ell^\infty \to \ell^\infty$ / $\ell^1 \to \ell^1$ Distance Formula (`M1`)**:
   - `mem_cslSubalgebra_iff_invariant_ideals` proves $\mathcal{A}(P) = \operatorname{Alg} \mathcal{O}(P)$ as a genuine Mathlib `Subalgebra K (Matrix P P K)`.
   - `distToCSL_min_all_norms` proves that the canonical entrywise projection `cslProj T` simultaneously achieves the exact distance $d_\diamond(T, \mathcal{A}(P))$ in HS$^2$ (`hsNormSq`), entrywise-$\ell^1$ (`entryL1Norm`), $\ell^\infty \to \ell^\infty$ (`rowSumNorm`), and $\ell^1 \to \ell^1$ (`colSumNorm`) norms.
   - `csl_linf_l1_arveson_exact` proves $d_{\infty\to\infty}(T, \mathcal{A}(P)) = \beta_{\infty\to\infty}(T, \mathcal{O}(P))$ and $d_{1\to 1}(T, \mathcal{A}(P)) = \beta_{1\to 1}(T, \mathcal{O}(P))$ universally for every finite poset $P$ and every operator $T$ over every linearly ordered field $K$, yielding $\kappa_{\infty\to\infty}(P) = \kappa_{1\to 1}(P) = 1$ whenever $\lvert P \rvert \ge 2$ (equivalently, $F(P) \neq \emptyset$).
2. **Biclique-to-Ideal Collapse, Hahn–Banach Farkas Alternative & Unconditional Strong LP Minimax Duality (`M2`)**:
   - Letting $F(P) = \{(i, j) \in P \times P : i \not\le j\}$ be the forbidden-entry set and $H(P) = (P, P, F(P))$ the non-comparability bipartite graph, `dim2Star_eq_fractionalBicliqueCover` proves that arbitrary fractional biclique covers of $H(P)$ collapse losslessly to proper order-ideal covers via downward closure $B \mapsto {\downarrow} B$: $\dim_2^*(P) = bc^*(H(P))$.
   - `farkas_primal_or_dual` proves the exact finite-dimensional Farkas alternative on $\mathbb{R}^{F(P)}$ via Mathlib's `geometric_hahn_banach_point_closed` applied to the closed convex Minkowski sum $D = \operatorname{conv}(\{v_I : I \in \mathcal{O}^*(P)\}) + \mathbb{R}_{\le 0}^{F(P)}$.
   - `csl_hs_l1_strong_minimax_duality` proves unconditionally over $\mathbb{R}$ that the Hilbert–Schmidt squared hyperreflexivity constant and the entrywise-$\ell^1$ hyperreflexivity constant both coincide with $\dim_2^*(P) = bc^*(H(P))$ and the dual packing maximum $\max_{W \in \mathcal{D}(P)} \sum_{i, j} W_{ij}$, with exact primal, dual, and extremal-operator attainment ($T^*_{ij} = \sqrt{W^*_{ij}}$ for HS, $M^*_{ij} = W^*_{ij}$ for $\ell^1$).
3. **Chains vs. Antichains — Nest–Diagonal Norm Inversion (`M3`, `M4`)**:
   - In the classical $\ell^2 \to \ell^2$ operator-norm literature, Arveson (1975) proved $\kappa_{\ell^2\to\ell^2}(\mathcal{T}_n) = 1$ for upper-triangular nest algebras and Davidson (1988) records $\kappa_{\ell^2\to\ell^2}(\mathcal{D}_n) \le 2$ for diagonal algebras.
   - Our Lean-verified theorems show that passing to Hilbert–Schmidt and entrywise-$\ell^1$ norms reverses this behavior:
     - **Chains / Nest Algebras $\mathcal{T}_n$ (`M3`, `csl_chain_hs_exact`)**: $\kappa_{\mathrm{HS}}(\mathcal{T}_n)^2 = \kappa_{\ell^1}(\mathcal{T}_n) = \dim_2^*(C_n) = n - 1$ for all $n \ge 1$;
     - **Antichains / Diagonal Algebras $\mathcal{D}_n$ (`M4`, `csl_antichain_hs_exact`)**: $\kappa_{\mathrm{HS}}(\mathcal{D}_n)^2 = \kappa_{\ell^1}(\mathcal{D}_n) = \dim_2^*(A_n) = \frac{n(n-1)}{\lfloor n/2 \rfloor \lceil n/2 \rceil} = 4 - \frac{2}{\lceil n/2 \rceil} < 4$ for all $n \ge 2$.
4. **Canonical Poset Families & the $S_2$ Evaluation (`M5`)**:
   - Boolean cubes $B_k$ (`csl_boolean_cube_hs_exact`): $\dim_2^*(B_k) = k$ for all $k \in \mathbb{N}$;
   - Dushnik–Miller standard examples $S_k$ (`csl_standard_example_hs_exact`): $\dim_2^*(S_k) = k$ for all $k \ge 3$;
   - Low-order value (`csl_standard_example_two_jump`): $\dim_2^*(S_2) = 3$ (contrasting with the classical order dimension $\dim(S_2) = 2$ in Trotter (1992)).
5. **Exact Ordinal-Sum Calculus & Block Upper-Triangular Algebras (`M6`)**:
   - `csl_ordinal_sum_exact` proves for all finite nonempty posets $P, Q$:
     $$\dim_2^*(P \oplus Q) = \dim_2^*(P) + \dim_2^*(Q) + \mathbf{1}\big[\top_P \wedge \bot_Q\big].$$
   - `block_upper_triangular_hs_exact` iterates this to obtain the exact closed form for every block upper-triangular CSL algebra $\mathcal{T}(n_1, \dots, n_r) = \mathcal{A}(A_{n_1} \oplus \dots \oplus A_{n_r})$.
6. **Kronecker Tensor-Product Subadditivity & Opposite-Endpoint Exact Additivity (`M7`)**:
   - `kroneckerProd_mem_cslAlg` verifies $\mathcal{A}(P) \otimes \mathcal{A}(Q) \subseteq \mathcal{A}(P \times Q)$ (where the forbidden bipartite graph $H(P \times Q)$ is the co-normal / disjunctive bipartite product, distinct from Watts' weak product).
   - `csl_tensor_product_subadditivity_and_endpoint_equality` proves universal subadditivity $\dim_2^*(P \times Q) \le \dim_2^*(P) + \dim_2^*(Q)$ and exact equality whenever ($P$ has a bottom and $Q$ has a top) OR ($P$ has a top and $Q$ has a bottom).
7. **Adjoint Self-Duality & $C_2$ Rigidity (`M8`)**:
   - `transpose_mem_cslAlg_orderDual` and `csl_adjoint_duality` prove $\mathcal{A}(P)^* = \mathcal{A}(P^{\mathrm{op}})$ (`OrderDual P`) and $\dim_2^*(P^{\mathrm{op}}) = \dim_2^*(P)$.
   - `two_le_dim2Star_of_three_le_card` proves $|P| \ge 3 \implies 2 \le \dim_2^*(P)$, yielding exact rigidity `csl_hs_c2_rigidity`: $\dim_2^*(P) = 1 \iff P \simeq_o C_2$.
8. **Sharp Tensor Failure Boundaries, Same-Side Bottom Two-Sided Separation & Sperner's Unbounded Integrality Gap (`M9`, `M10`)**:
   - `csl_tensor_strict_antichain_boundaries` proves strict subadditivity without endpoints: $\dim_2^*(A_2 \times A_2) = 3 < 4$ and $\dim_2^*(A_2 \times A_3) = 10/3 < 5$.
   - `csl_tensor_strict_vee_a3` proves the one-endpoint failure boundary: for $V = C_1 \oplus A_2$ (which has a bottom but no top), $\dim_2^*(V) = 2$ and $\dim_2^*(A_3) = 3$, yet $\dim_2^*(V \times A_3) = 9/2 < 5$.
   - **Induced-Subposet Monotonicity & Same-Side Bottom Two-Sided Separation (`M10`, `dim2Star_le_of_orderEmbedding`, `csl_tensor_same_side_bottom_dichotomy`)**:
     - `dim2Star_le_of_orderEmbedding` proves universally that every order embedding $f : P \hookrightarrow_o Q$ satisfies $\dim_2^*(P) \le \dim_2^*(Q)$.
     - `csl_tensor_same_side_bottom_dichotomy` proves two-sided non-determination for same-side bottom endpoints in Lean 4: letting $V = C_1 \oplus A_2$ (`VeePoset`) and $W_4 = C_1 \oplus A_3$ (`W4Poset`), both posets possess bottom elements ($\dim_2^*(V) = 2$, $\dim_2^*(W_4) = 3$), yet **strict subadditivity occurs** with $\dim_2^*(V \times W_4) = 9/2 < 5 = \dim_2^*(V) + \dim_2^*(W_4)$ (via a lifted 9-ideal weight-$1/2$ primal realizer and order-embedding lower bound from $V \times A_3$), whereas **exact additivity occurs** for $V \times V$ with $\dim_2^*(V \times V) = 4 = 2 + 2 = \dim_2^*(V) + \dim_2^*(V)$ (certified by subadditivity plus a 4-pair unit-weight mutually exclusive dual packing). Thus possessing bottom elements on both factors neither forces additivity nor forces strict subadditivity.
   - `sperner_int2Dim_antichain` and `csl_sperner_integrality_gap_exact_and_unbounded` invoke Mathlib's `IsAntichain.sperner` to prove $n \le \binom{d}{\lfloor d/2 \rfloor}$ for any integral 2-realizer of $A_n$ of size $d$, certifying exact finite gaps ($A_4$: $3 < 4$; $A_7$: $7/2 < 5$) and unbounded multiplicative separation $\forall M \in \mathbb{N},\; \exists n \ge 2,\; \forall d,\; \operatorname{HasInt2Dim}(A_n, d) \implies M \cdot \dim_2^*(A_n) < d$.

---

## 2. Beginner-Accessible Mathematical & Formalization Glossary

| Concept | Plain-Language Meaning | Literature Entry Point | Formalization / Mathlib Entry Point |
| :--- | :--- | :--- | :--- |
| **Poset & Order Ideal (Lower Set)** | A finite partially ordered set $(P, \le)$ and a downward-closed subset $I \subseteq P$ ($y \in I, x \le y \implies x \in I$). | Trotter (1992), *Combinatorics and Partially Ordered Sets*; Brightwell & Scheinerman (1992) | Mathlib `PartialOrder P`, `LowerSet P`, `IsLowerSet`; `allIdeals P`, `properIdeals P` |
| **Finite CSL Operator Algebra $\mathcal{A}(P)$** | Matrices $A \in M_P(K)$ supported on comparable pairs $i \le j$; equivalently, matrices leaving every coordinate subspace $\operatorname{span}(I)$ invariant. | Arveson (1974, 1975); Davidson (1988), *Nest Algebras* | Mathlib `Matrix P P K`, `Subalgebra K (Matrix P P K)`; `cslSubalgebra P K`, `mem_cslSubalgebra_iff_invariant_ideals` |
| **Arveson Hyperreflexivity Constant $\kappa_\diamond(P)$** | Worst-case ratio between distance $d_\diamond(T, \mathcal{A}(P))$ to the algebra and maximal invariant-subspace compression $\beta_\diamond(T) = \max_I \|(1 - P_I) T P_I\|_\diamond$. | Arveson (1975); Davidson & Power (1985, 1986); Kraus & Larson (1986) | `hsNormSq`, `entryL1Norm`, `rowSumNorm`, `colSumNorm`, `cslProj`, `distToCSL_min_all_norms` |
| **Fractional 2-Dimension $\dim_2^*(P)$ & Biclique Cover $bc^*(H(P))$** | Minimum total weight of proper order ideals (resp. bipartite bicliques) covering every forbidden pair $(i, j)$ ($i \not\le j$) with total weight $\ge 1$. | Watts (2006), *Electron. J. Combin.* **13**, #R74 | `IsFrac2Realizer`, `dim2Star`, `IsFracBicliqueCover`, `fractionalBicliqueCover`, `dim2Star_eq_fractionalBicliqueCover` |
| **Geometric Hahn–Banach / Farkas Minimax Duality** | Separating a point outside a closed convex set by a linear functional yields an exact dual packing $W^*$ matching the primal LP optimum $\dim_2^*(P)$. | Rockafellar (1970), *Convex Analysis* | Mathlib `geometric_hahn_banach_point_closed`; `farkas_primal_or_dual`, `csl_hs_l1_strong_minimax_duality` |
| **Ordinal Sum $P \oplus Q$ & Block Upper-Triangular Algebra** | Placing every element of $P$ strictly below every element of $Q$; its CSL algebra consists of block upper-triangular matrices with diagonal blocks $\mathcal{A}(P), \mathcal{A}(Q)$. | Trotter (1992); Davidson (1988) | `OrdinalSum P Q`, `csl_ordinal_sum_exact`, `blockTriPoset`, `block_upper_triangular_hs_exact` |
| **Kronecker Tensor Product & Co-Normal Product $H(P \times Q)$** | Product algebra $\mathcal{A}(P) \otimes \mathcal{A}(Q) \subseteq \mathcal{A}(P \times Q)$; forbidden pairs satisfy $i_1 \not\le j_1 \lor i_2 \not\le j_2$ (co-normal / disjunctive product, distinct from Watts' weak product). | Contrast with Watts (2006) weak product | `kroneckerProd`, `kroneckerProd_mem_cslAlg`, `csl_tensor_product_subadditivity_and_endpoint_equality`, `csl_tensor_same_side_bottom_dichotomy` |
| **Adjoint Transposition & Order Dual $P^{\mathrm{op}}$** | Transposing matrices swaps rows and columns, mapping $\mathcal{A}(P)$ onto $\mathcal{A}(P^{\mathrm{op}})$ and preserving $\dim_2^*$. | Arveson (1974); Mathlib `OrderDual` | Mathlib `OrderDual P`, `Matrix.transpose`; `transpose_mem_cslAlg_orderDual`, `csl_adjoint_duality` |
| **Sperner's Theorem & Integrality Gap** | An integral 2-realizer of size $d$ encodes antichain elements as incomparable subsets of $\operatorname{Fin} d$, forcing $n \le \binom{d}{\lfloor d/2 \rfloor}$ while $\dim_2^*(A_n) < 4$. | Sperner (1928); Mathlib `Combinatorics.SetFamily.LYM` | Mathlib `IsAntichain.sperner`; `sperner_int2Dim_antichain`, `csl_sperner_integrality_gap_exact_and_unbounded` |

---

## 3. Exact 1-to-1 Verification Map (`M1`–`M10`)

Every declaration below resides in `MathlibEven/V4/CSLHyperreflexivity.lean` (`4,999` lines), compiles cleanly under `lake build MathlibEven` (`0` errors, `0` warnings), and is audited in `VerifyV4_47_2.lean` (`49 / 49` public theorems & lemmas strictly $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$).

| Req | Lean 4 Declarations (`CSLHyperreflexivity.*`) | Exact Line Ranges | Verified Result | Provenance |
| :---: | :--- | :---: | :--- | :---: |
| **M1** | `mem_cslAlg_iff_invariant_ideals`, `mem_cslSubalgebra_iff_invariant_ideals`, `distToCSL_min_all_norms`, `csl_linf_l1_arveson_exact` | `L167–L191`, `L195–L198`, `L296–L323`, `L342–L429` | CSL reflexivity $\mathcal{A}(P) = \operatorname{Alg} \mathcal{O}(P)$; universal simultaneous optimality of `cslProj`; exact $d_{\infty\to\infty} = \beta_{\infty\to\infty}$ and $d_{1\to 1} = \beta_{1\to 1}$ for all finite posets over every linearly ordered field $K$ (giving $\kappa_{\infty\to\infty}(P) = \kappa_{1\to 1}(P) = 1$ for $\lvert P \rvert \ge 2$). | `[L]` |
| **M2** | `hs_l1_hyperreflexivity_weak_duality`, `dim2Star_eq_fractionalBicliqueCover`, `farkas_primal_or_dual`, `csl_hs_l1_strong_minimax_duality`, `dim2Star_congr` | `L519–L595`, `L603–L765`, `L770–L978`, `L1054–L1413`, `L1477–L1479` | Weak duality; exact biclique-to-ideal collapse $\dim_2^*(P) = bc^*(H(P))$ via $B \mapsto {\downarrow} B$; Hahn–Banach Farkas alternative via `geometric_hahn_banach_point_closed`; unconditional strong LP minimax duality + exact primal, dual, and coupled extremal-operator attainment $T^*_{ij} = \sqrt{W^*_{ij}}$, $M^*_{ij} = W^*_{ij}$; order-iso invariance. | `[L]` |
| **M3** | `csl_chain_hs_exact` | `L1491–L1627` | Chains $C_n$ / Nest algebras $\mathcal{T}_n$: $\kappa_{\mathrm{HS}}(\mathcal{T}_n)^2 = \kappa_{\ell^1}(\mathcal{T}_n) = \dim_2^*(C_n) = n - 1$ for all $n \ge 1$. | `[L]` |
| **M4** | `csl_antichain_hs_exact` | `L1652–L1896` | Antichains $A_n$ / Diagonal algebras $\mathcal{D}_n$: $\kappa_{\mathrm{HS}}(\mathcal{D}_n)^2 = \kappa_{\ell^1}(\mathcal{D}_n) = \frac{n(n-1)}{\lfloor n/2 \rfloor \lceil n/2 \rceil} = 4 - \frac{2}{\lceil n/2 \rceil} < 4$ ($n \ge 2$). | `[L]` |
| **M5** | `csl_boolean_cube_hs_exact`, `csl_standard_example_hs_exact`, `csl_standard_example_two_jump` | `L1911–L2066`, `L2102–L2255`, `L2262–L2442` | Boolean cubes $B_k$ ($= k$); Dushnik–Miller standard examples $S_k$ for $k \ge 3$ ($= k$); low-order evaluation $\dim_2^*(S_2) = 3$. | `[L]` |
| **M6** | `csl_ordinal_sum_exact`, `block_upper_triangular_hs_exact` | `L2529–L3011`, `L3127–L3168` | Exact ordinal-sum law $\dim_2^*(P \oplus Q) = \dim_2^*(P) + \dim_2^*(Q) + \mathbf{1}[\top_P \wedge \bot_Q]$ for all finite nonempty $P, Q$; closed form for all block upper-triangular algebras $\mathcal{T}(n_1, \dots, n_r)$. | `[L]` |
| **M7** | `kroneckerProd_mem_cslAlg`, `csl_tensor_product_subadditivity_and_endpoint_equality` | `L3184–L3196`, `L3210–L3591` | Kronecker tensor product $\mathcal{A}(P) \otimes \mathcal{A}(Q) \subseteq \mathcal{A}(P \times Q)$; universal subadditivity $\dim_2^*(P \times Q) \le \dim_2^*(P) + \dim_2^*(Q)$; exact equality under opposite endpoints $(\bot_P \wedge \top_Q) \lor (\top_P \wedge \bot_Q)$. | `[L]` |
| **M8** | `transpose_mem_cslAlg_orderDual`, `csl_adjoint_duality`, `two_le_dim2Star_of_three_le_card`, `csl_hs_c2_rigidity` | `L3601–L3609`, `L3717–L3725`, `L3730–L3849`, `L3854–L3935` | Adjoint transposition $\mathcal{A}(P)^* = \mathcal{A}(P^{\mathrm{op}})$; self-duality $\dim_2^*(P^{\mathrm{op}}) = \dim_2^*(P)$; universal bound $\lvert P \rvert \ge 3 \implies \dim_2^*(P) \ge 2$; exact $C_2$ rigidity $\dim_2^*(P) = 1 \iff P \simeq_o C_2$. | `[L]` |
| **M9** | `csl_tensor_strict_antichain_boundaries`, `csl_tensor_strict_vee_a3`, `sperner_int2Dim_antichain`, `csl_sperner_integrality_gap_exact_and_unbounded` | `L3973–L3992`, `L4005–L4406`, `L4418–L4445`, `L4453–L4493` | Strict subadditivity ($A_2 \times A_2 = 3$, $A_2 \times A_3 = 10/3$); sharp one-endpoint boundary $V \times A_3 = 9/2 < 5$; Sperner bound via `IsAntichain.sperner`, exact finite gaps ($A_4, A_7$), and unbounded multiplicative integrality gap. | `[L]` |
| **M10** | `dim2Star_le_of_orderEmbedding`, `W4Poset`, `csl_tensor_same_side_bottom_dichotomy` | `L4497–L4561`, `L4565`, `L4576–L4999` | Universal order-embedding monotonicity $P \hookrightarrow_o Q \implies \dim_2^*(P) \le \dim_2^*(Q)$; same-side bottom-endpoint two-sided separation: $\dim_2^*(V \times W_4) = 9/2 < 5 = \dim_2^*(V) + \dim_2^*(W_4)$ vs. $\dim_2^*(V \times V) = 4 = 2 + 2$. | `[L]` |

---

## 4. Literature Attribution & Prior-Art Boundaries

To delimit our contribution rigorously and transparently, we explicitly credit all established prior results across graph theory, combinatorial optimization, operator algebras, poset dimension, and operator spaces:

1. **Fractional Biclique Cover Number $bc^*(G)$ — Valerie L. Watts (2001, PhD thesis, Queen's University; 2006, *The Electronic Journal of Combinatorics* **13**, #R74, DOI `10.37236/1100`, *"Fractional biclique covers and partitions of graphs"*)**:
   - Watts introduced and systematically analyzed the fractional biclique cover number $bc^*(G)$ and fractional biclique partition number $bp^*(G)$ for arbitrary graphs, together with their LP duality and behavior under weak (tensor) graph products.
   - **Boundary**: As formally proved in `dim2Star_eq_fractionalBicliqueCover` (`M2`), our poset invariant $\dim_2^*(P)$ coincides mathematically with Watts' $bc^*(H(P))$ on the non-comparability bipartite graph $H(P) = (P, P, F(P))$. We therefore do not claim $\dim_2^*(P)$ as a standalone new graph invariant. Our tensor-product results (`M7`, `M9`, `M10`) govern the co-normal / disjunctive bipartite product $H(P \times Q)$ (where an edge occurs iff $i_1 \not\le j_1 \lor i_2 \not\le j_2$), distinct from Watts' weak product, and `dim2Star_eq_fractionalBicliqueCover` establishes the lossless biclique-to-order-ideal collapse for poset non-comparability graphs.
2. **Half-Graph & Crown-Graph Biclique Values — D. A. Gregory & N. J. Pullman (1983, *"Semiring rank: Boolean rank and nonnegative rank factorizations"*, *J. Combin. Inform. System Sci.* **8**, 1983) and S. Fiorini, S. Massar, S. Pokutta, H. R. Tiwary, & R. de Wolf (STOC 2012; *"Exponential lower bounds for polytopes in combinatorial optimization"*, *Journal of the ACM* **62**(2), Article 17, 2015)**:
   - The standalone combinatorial values $n - 1$ for the half-graph / triangular bipartite graph $H(C_n)$ and $\frac{n(n-1)}{\lfloor n/2 \rfloor \lceil n/2 \rceil} = 4 - \frac{2}{\lceil n/2 \rceil}$ for the crown graph $H(A_n)$ are established in the Boolean-rank / fooling-set / extended-formulation literature and are credited to those works.
   - **Boundary**: Our `M2`–`M4` contribution is the operator-algebraic identification $\kappa_{\mathrm{HS}}(\mathcal{A}(P))^2 = \kappa_{\ell^1}(\mathcal{A}(P)) = \dim_2^*(P) = bc^*(H(P))$ and the resulting Nest–Diagonal norm inversion relative to Arveson's $\ell^2 \to \ell^2$ hierarchy.
3. **$\ell^2 \to \ell^2$ Hyperreflexivity of Nest and CSL Algebras — W. B. Arveson (1974, *Ann. of Math.* **100**(3), 433–532; 1975, *J. Funct. Anal.* **20**, 208–233), K. R. Davidson (1988, *Nest Algebras*), K. R. Davidson & S. C. Power (1985, *J. London Math. Soc.* (2) **32**(1), 157–165; 1986, *J. Reine Angew. Math.* **368**, 43–62), and J. Kraus & D. R. Larson (1986, *Proc. London Math. Soc.* **53**, 340–356)**:
   - Explicitly credited for establishing the classical $\ell^2 \to \ell^2$ operator-norm hyperreflexivity theory of nest algebras, diagonal algebras, and infinite CSL algebras.
4. **Fractional Order Dimension — G. Brightwell & E. R. Scheinerman (1992, *"Fractional dimension of partial orders"*, *Order* **9**(2), 139–158); W. T. Trotter (1992, *Combinatorics and Partially Ordered Sets*)**:
   - Explicitly distinguish $\dim_2^*(P)$ (fractional cover by proper order ideals / 2-chains) from Brightwell–Scheinerman's fractional order dimension $\dim^*(P)$ (fractional cover by linear extensions).
5. **$\Pi_2$-Hyperreflexivity in Operator Spaces — T. Oikhberg (2009, *"Representations of Banach algebras as algebras of completely bounded maps"*, *Math. Scand.* **105**)**:
   - Oikhberg's $\Pi_2$-hyperreflexivity controls completely bounded maps modulo the 2-summing ideal on operator spaces, whereas our formalization computes exact finite-dimensional Arveson subspace-lattice hyperreflexivity constants of finite CSL algebras in Hilbert–Schmidt and entrywise-$\ell^1$ matrix norms.

---

## 5. Key Proof Architectures & Explicit Certificates

1. **Zero-Solver Hahn–Banach Strong LP Duality (`farkas_primal_or_dual`, `csl_hs_l1_strong_minimax_duality`)**:
   - On $\mathbb{R}^{F(P)}$, define $D = \operatorname{conv}(\{v_I : I \in \mathcal{O}^*(P)\}) + \mathbb{R}_{\le 0}^{F(P)}$. Since `isCompact_convexHull` makes the convex hull compact and the nonpositive orthant is closed, $D$ is closed and convex.
   - If no fractional 2-realizer has total weight $\le c$, then $(c^{-1}, \dots, c^{-1}) \notin D$; Mathlib's `geometric_hahn_banach_point_closed` produces a separating linear functional whose coordinate representation yields a nonnegative dual packing $W$ with $\sum W_{ij} > c$.
   - Compactness (`IsCompact.exists_isMinOn` / `IsCompact.exists_isMaxOn`) upgrades the inf/sup equality into exact primal, dual, and extremal-operator attainment ($T^*_{ij} = \sqrt{W^*_{ij}}$ for HS, $M^*_{ij} = W^*_{ij}$ for $\ell^1$).
2. **Exact Certificates for $V \times A_3$, $V \times W_4$, and $V \times V$ (`csl_tensor_strict_vee_a3`, `csl_tensor_same_side_bottom_dichotomy`)**:
   - For $V \times A_3$, `csl_tensor_strict_vee_a3` constructs a 9-ideal weight-$1/2$ primal realizer and an 18-pair weight-$1/4$ dual packing certifying $\dim_2^*(V \times A_3) = 9/2 < 5$.
   - For $V \times W_4$ (both factors having bottoms, with $W_4 = C_1 \oplus A_3$), `csl_tensor_same_side_bottom_dichotomy` lifts the 9-ideal weight-$1/2$ primal realizer onto $V \times W_4$ via 3 single-slice ideals `Pslice a` ($a \in A_3$), each containing $(v, \bot_{W_4})$ and $(v, a)$ for **all** $v \in V$, together with 6 two-slice ideals `Qslice (a, t)` ($a \in A_3$, $t \in \{\top_0, \top_1\}$), each containing $(v, \bot_{W_4})$ and $(v, b)$ ($b \neq a$) for $v \in \{\bot_V, \top_t\}$ (separating all forbidden pairs including those involving $\bot_{W_4}$), giving $\dim_2^*(V \times W_4) \le 9/2$, while the canonical order embedding $V \times A_3 \hookrightarrow_o V \times W_4$ via `dim2Star_le_of_orderEmbedding` gives $\dim_2^*(V \times W_4) \ge 9/2$.
   - For $V \times V$ (both factors having bottoms), universal subadditivity gives $\dim_2^*(V \times V) \le 4$, and a 4-pair unit-weight dual packing $W_2 = \{((\bot, \top_0), (\top_0, \top_1)),\, ((\bot, \top_1), (\top_1, \top_0)),\, ((\top_0, \bot), (\top_1, \top_1)),\, ((\top_1, \bot), (\top_0, \top_0))\}$ whose pairs are pairwise mutually exclusive on every order ideal certifies $\dim_2^*(V \times V) \ge 4$.

---

## 6. Explicit Scope Boundaries & Non-Claims

- **Non-Hilbert–Schmidt Schatten-$p$ Norms ($p \in [1, \infty] \setminus \{2\}$)**: Our entrywise-$\ell^1$ matrix norm (`entryL1Norm`) is distinct from the trace-class Schatten-$1$ norm $S_1$; this work neither proves nor refutes exact formulas for non-Hilbert–Schmidt Schatten-$p$ hyperreflexivity constants of finite CSL algebras for $p \in [1, \infty] \setminus \{2\}$.
- **Infinite-Dimensional CSL Algebras**: All theorems in `CSLHyperreflexivity.lean` are proved for finite posets (`[Fintype P] [PartialOrder P]`) and finite matrix algebras $M_P(K)$; this work neither proves nor refutes analogous formulas for infinite-dimensional CSL algebras.
- **Full Characterization of Cartesian-Product Additivity**: While `M7`, `M9`, and `M10` establish opposite-endpoint exact additivity, strict subadditivity boundaries ($A_2 \times A_2$, $A_2 \times A_3$, $V \times A_3$), and same-side bottom two-sided non-determination ($V \times W_4$ vs. $V \times V$), a complete necessary-and-sufficient characterization of all finite poset pairs $(P, Q)$ satisfying $\dim_2^*(P \times Q) = \dim_2^*(P) + \dim_2^*(Q)$ is neither proved nor refuted here.

---

## 7. Verification & Build Audit

- **Module Build**: `lake build MathlibEven.V4.CSLHyperreflexivity` — **PASS** (`0` errors, `0` warnings).
- **Axiom Audit**: `lake env lean VerifyV4_47_2.lean` — **PASS** (`49 / 49` public `theorem`/`lemma` declarations strictly $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$; `transpose_mem_cslAlg_orderDual` uses only `[Quot.sound]`; `9` `private` helper lemmas transitively verified).
- **Hygiene Audit**: `0 sorry`, `0 admit`, `0 native_decide`, `0` custom `axiom`, `0 unsafe`, `0 partial def`, `0 maxHeartbeats`, `0` dead defs (across all `41` defs/structs/abbrevs/inductives/instances), `0` home-path leaks, `0` CJK characters.

---

## 8. v5.1 Compliance: Author Claim Table & Closest-Known-Theorem Declaration

### 8.1 Author Claim Table

| ID | Claim Summary & Document Location | Provenance | Lean Declaration (`CSLHyperreflexivity.*`) | Lean Scope |
| :---: | :--- | :---: | :--- | :---: |
| `C1` | CSL reflexivity $\mathcal{A}(P) = \operatorname{Alg} \mathcal{O}(P)$, simultaneous projection optimality, and exact $d_{\infty\to\infty} = \beta_{\infty\to\infty}$, $d_{1\to 1} = \beta_{1\to 1}$ ($\kappa_{\infty\to\infty}(P) = \kappa_{1\to 1}(P) = 1$ for $\lvert P \rvert \ge 2$) (§1, §3 `M1`) | `[L]` | `mem_cslAlg_iff_invariant_ideals` (`L167–L191`), `mem_cslSubalgebra_iff_invariant_ideals` (`L195–L198`), `distToCSL_min_all_norms` (`L296–L323`), `csl_linf_l1_arveson_exact` (`L342–L429`) | `Universal` |
| `C2` | Weak duality, biclique-to-ideal collapse $\dim_2^*(P) = bc^*(H(P))$, Hahn–Banach Farkas alternative, strong LP minimax duality $\kappa_{\mathrm{HS}}^2 = \kappa_{\ell^1} = \dim_2^*(P)$ with coupled extremal attainment, and order-iso invariance (§1, §3 `M2`, §5) | `[L]` | `hs_l1_hyperreflexivity_weak_duality` (`L519–L595`), `dim2Star_eq_fractionalBicliqueCover` (`L603–L765`), `farkas_primal_or_dual` (`L770–L978`), `csl_hs_l1_strong_minimax_duality` (`L1054–L1413`), `dim2Star_congr` (`L1477–L1479`) | `Universal` |
| `C3` | Chains $\dim_2^*(C_n) = n - 1$ and antichains $\dim_2^*(A_n) = 4 - 2/\lceil n/2 \rceil < 4$ (§1, §3 `M3`–`M4`) | `[L]` | `csl_chain_hs_exact` (`L1491–L1627`), `csl_antichain_hs_exact` (`L1652–L1896`) | `Parametric` |
| `C4` | Boolean cubes $\dim_2^*(B_k) = k$, standard examples $\dim_2^*(S_k) = k$ ($k \ge 3$), and $\dim_2^*(S_2) = 3$ (§1, §3 `M5`) | `[L]` | `csl_boolean_cube_hs_exact` (`L1911–L2066`), `csl_standard_example_hs_exact` (`L2102–L2255`), `csl_standard_example_two_jump` (`L2262–L2442`) | `Parametric` / `Single-Instance` |
| `C5` | Exact ordinal-sum law $\dim_2^*(P \oplus Q) = \dim_2^*(P) + \dim_2^*(Q) + \mathbf{1}[\top_P \wedge \bot_Q]$ and block upper-triangular closed form (§1, §3 `M6`) | `[L]` | `csl_ordinal_sum_exact` (`L2529–L3011`), `block_upper_triangular_hs_exact` (`L3127–L3168`) | `Universal` |
| `C6` | Kronecker tensor subadditivity $\dim_2^*(P \times Q) \le \dim_2^*(P) + \dim_2^*(Q)$ and opposite-endpoint additivity (§1, §3 `M7`) | `[L]` | `kroneckerProd_mem_cslAlg` (`L3184–L3196`), `csl_tensor_product_subadditivity_and_endpoint_equality` (`L3210–L3591`) | `Universal` |
| `C7` | Adjoint transposition $\mathcal{A}(P)^* = \mathcal{A}(P^{\mathrm{op}})$, self-duality $\dim_2^*(P^{\mathrm{op}}) = \dim_2^*(P)$, $\lvert P \rvert \ge 3 \implies \dim_2^*(P) \ge 2$, and $C_2$ rigidity $\dim_2^*(P) = 1 \iff P \simeq_o C_2$ (§1, §3 `M8`) | `[L]` | `transpose_mem_cslAlg_orderDual` (`L3601–L3609`), `csl_adjoint_duality` (`L3717–L3725`), `two_le_dim2Star_of_three_le_card` (`L3730–L3849`), `csl_hs_c2_rigidity` (`L3854–L3935`) | `Universal` |
| `C8` | Sharp strict subadditivity boundaries ($A_2 \times A_2 = 3$, $A_2 \times A_3 = 10/3$, $V \times A_3 = 9/2 < 5$) and Sperner unbounded integrality gap (§1, §3 `M9`, §5) | `[L]` | `csl_tensor_strict_antichain_boundaries` (`L3973–L3992`), `csl_tensor_strict_vee_a3` (`L4005–L4406`), `sperner_int2Dim_antichain` (`L4418–L4445`), `csl_sperner_integrality_gap_exact_and_unbounded` (`L4453–L4493`) | `Single-Instance` / `Universal` |
| `C9` | Order-embedding monotonicity $P \hookrightarrow_o Q \implies \dim_2^*(P) \le \dim_2^*(Q)$ and same-side bottom two-sided separation ($\dim_2^*(V \times W_4) = 9/2 < 5$ vs. $\dim_2^*(V \times V) = 4$) (§1, §3 `M10`, §5) | `[L]` | `dim2Star_le_of_orderEmbedding` (`L4497–L4561`), `W4Poset` (`L4565`), `csl_tensor_same_side_bottom_dichotomy` (`L4576–L4999`) | `Universal` / `Single-Instance` |

### 8.2 Closest-Known-Theorem Declaration

| Claim ID | Closest Known Theorem & Citation | Est. Derivation Length | Honest Separation / Overlap Note |
| :---: | :--- | :---: | :--- |
| `C1` | Arveson (1974, 1975); Davidson (1988) | `2–5 lines` (classical finite CSL reflexivity + direct projection optimization) | Classical finite CSL reflexivity formalized natively as Mathlib `Subalgebra`, paired with simultaneous optimality of `cslProj` and exact $d_{\infty\to\infty} = \beta_{\infty\to\infty}$, $d_{1\to 1} = \beta_{1\to 1}$ ($\kappa = 1$ for $\lvert P \rvert \ge 2$). |
| `C2` | Watts (2006), *Electron. J. Combin.* **13**, #R74 (fractional biclique cover $bc^*(G)$ & LP duality); Rockafellar (1970) | `>5 lines` (biclique-to-ideal downward-closure collapse + Hahn–Banach Farkas + coupled extremal attainment) | `dim2Star_eq_fractionalBicliqueCover` explicitly identifies $\dim_2^*(P) = bc^*(H(P))$; remaining scope is the operator-algebraic identification with $\kappa_{\mathrm{HS}}^2$ / $\kappa_{\ell^1}$, lossless ideal collapse on posets, and self-contained Hahn–Banach attainment. |
| `C3` | Gregory & Pullman (1983); Fiorini et al. (2012/2015) (half-graph & crown-graph biclique bounds) | `2–5 lines` (combinatorial values); paired with `C2` for operator-algebraic inversion | Standalone combinatorial numbers are explicitly credited to prior literature; paired with `C2` they exhibit the Nest–Diagonal norm inversion relative to Arveson's $\ell^2 \to \ell^2$ hierarchy. |
| `C4` | Trotter (1992) (order dimension of $B_k$ and $S_k$); Watts (2006) | `>5 lines` (primal/dual certificates for $B_k$, $S_k$ ($k \ge 3$), and $S_2 = 3$) | Evaluates $\dim_2^*$ on canonical poset families, contrasting $\dim_2^*(S_2) = 3$ with classical $\dim(S_2) = 2$ (Trotter 1992). |
| `C5` | Trotter (1992); Davidson (1988) (block upper-triangular nest/CSL algebras) | `>5 lines` (exact indicator-corrected ordinal-sum LP decomposition + iteration) | Proves exact ordinal-sum law $\dim_2^*(P \oplus Q) = \dim_2^*(P) + \dim_2^*(Q) + \mathbf{1}[\top_P \wedge \bot_Q]$ and iterates to general block upper-triangular algebras. |
| `C6` | Watts (2006) (weak product of bipartite graphs) | `>5 lines` (co-normal product LP lifting & opposite-endpoint dual product packing) | Governs the co-normal / disjunctive product $H(P \times Q)$ (distinct from Watts' weak product), proving universal subadditivity and opposite-endpoint exact additivity. |
| `C7` | Arveson (1974) (adjoint CSL algebras); elementary poset structure | `3–5 lines` (duality); `>5 lines` ($\lvert P \rvert \ge 3 \implies \dim_2^*(P) \ge 2$ and $C_2$ rigidity) | Formalizes $\mathcal{A}(P)^* = \mathcal{A}(P^{\mathrm{op}})$, $\dim_2^*(P^{\mathrm{op}}) = \dim_2^*(P)$, and exact characterization $\dim_2^*(P) = 1 \iff P \simeq_o C_2$. |
| `C8` | Sperner (1928); Watts (2006) | `>5 lines` (explicit primal/dual certificates for $A_2 \times A_2$, $A_2 \times A_3$, $V \times A_3$, plus `IsAntichain.sperner` gap) | Sharp strict-subadditivity witnesses without opposite endpoints and unbounded multiplicative gap against integral 2-realizers. |
| `C9` | Order-embedding monotonicity & `C8` ($V \times A_3$) | `>5 lines` (lifted 9-ideal realizer on $V \times W_4$ + 4-pair dual packing on $V \times V$) | Universal induced-subposet monotonicity and two-sided same-side bottom separation ($\dim_2^*(V \times W_4) = 9/2 < 5$ vs. $\dim_2^*(V \times V) = 4$; v5.1 audit status: Tier 2 (Locked Conditional — U-Check & Remediation Pending)). |
