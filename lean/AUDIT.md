# Kernel axiom audit

Lean reported dependencies for 48 distinct declarations in 46 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `MazurDual.Continuum.theorem_4` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.Continuum.theorem_4_ceilings` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.Continuum.theorem_4_correlators` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.Continuum.theorem_4_spectrum` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.Continuum.theorem_4_translation` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.Continuum.theorem_4_two_body_correlators` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.Continuum.theorem_4_two_body_gain` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.Continuum.theorem_4_zero` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.EigenBasis.bkm_eq` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.EigenBasis.ground_relations` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.EigenBasis.tendsto_average_currentCorrelation` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.EigenBasis.tendsto_plateau_div` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.TwoBranch.isTwist` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.TwoBranch.two_branches` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.TwoLevel.attained` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.degenerate_ground_state` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.drude_eq_stiffness_add_plateau` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.eq_pinv_iff` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.lemma_1` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.lemma_1_zero` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.proposition_1_no_doublon` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.proposition_1_single` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.proposition_1_transition` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.stiffness_eq` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.stiffness_nonneg_of_isLocalMin` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.theorem_1` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.theorem_1_mono` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.theorem_1_zero` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.theorem_2_bracket` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.theorem_2_closing` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.theorem_2_saturation` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.theorem_2_simple_ground_state` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.theorem_3_finite` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.theorem_3_finite_range` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.theorem_3_limit` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.theorem_5_bosons_open` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.theorem_5_bosons_periodic` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.theorem_5_commutation` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.theorem_5_fermions_open` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.theorem_5_fermions_periodic` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.theorem_6_bound` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.theorem_6_conductivity` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.theorem_6_limit` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.theorem_6_moments` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.theorem_6_saturation` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.theorem_6_zero` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.theorem_7_bound` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `MazurDual.theorem_7_intraband` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
