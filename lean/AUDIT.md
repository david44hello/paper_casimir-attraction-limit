# Kernel axiom audit

Lean reported dependencies for 36 distinct declarations in 29 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 11.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `CasimirCeiling.WaveFamily.energy` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `CasimirCeiling.WaveFamily.hasDerivAt` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `CasimirCeiling.WaveFamily.pressure` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `CasimirCeiling.changeFormula_scalar` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `CasimirCeiling.corollary_3_6` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `CasimirCeiling.corollary_3_7` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `CasimirCeiling.corollary_3_7_large_distance` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `CasimirCeiling.corollary_3_7_number` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `CasimirCeiling.corollary_4_2` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `CasimirCeiling.corollary_4_2_scattering` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `CasimirCeiling.determinant_converges` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `CasimirCeiling.exchange_logDet` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `CasimirCeiling.exists_cell` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `CasimirCeiling.exists_period` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `CasimirCeiling.fredholmDet_eq_det` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `CasimirCeiling.hasDerivAt_exchange` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `CasimirCeiling.ideal_values_converge` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `CasimirCeiling.inner_inverse_le` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `CasimirCeiling.lemma_2_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `CasimirCeiling.lemma_2_1_maxwell` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `CasimirCeiling.mean_spectral` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `CasimirCeiling.mirrors_satisfy` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `CasimirCeiling.proposition_3_3` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `CasimirCeiling.proposition_3_5` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `CasimirCeiling.proposition_3_5_vacuum` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `CasimirCeiling.scattering_formula_converges` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `CasimirCeiling.tendsto_finite_det` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `CasimirCeiling.theorem_3_1` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `CasimirCeiling.theorem_3_1_mirrors` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `CasimirCeiling.theorem_3_2` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `CasimirCeiling.theorem_3_2_mirrors` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `CasimirCeiling.theorem_3_4` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `CasimirCeiling.theorem_3_4_mirrors` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `CasimirCeiling.theorem_3_4_vacuum` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `CasimirCeiling.theorem_4_1` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `CasimirCeiling.theorem_4_1_scattering` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
