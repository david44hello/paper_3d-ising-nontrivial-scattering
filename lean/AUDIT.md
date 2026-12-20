# Kernel axiom audit

Lean reported dependencies for 25 distinct declarations in 25 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `IsingNontrivialScattering.cor_lszangles` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.interfaces_nonvacuous` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.lem_fourrows` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.lem_lszdouble` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.lem_lszsource` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.lem_productgap` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.prop_fixedisk` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.prop_lszphysical` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.prop_oddspectrum_even_gap` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.prop_oddspectrum_odd_discrete` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.prop_strict` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.sec2_continuum_thresholds` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.sec2_dyadic_count_and_sampling` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.sec2_multiparticle_kinematics` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.sec2_odd_quadruple_threshold` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.sec2_twisted_trace_doubling` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.sec3_filter_poly_properties` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.sec3_pair_coords_geometry` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.sec4_subthreshold_pole_limit` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.sec4_volume_limit_fourrows` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.sec5_two_regime_decay` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.sec6_boost_kinematics` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.sec6_disjoint_arcs_exist` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.sec6_lsz_kernel_onshell` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.thm_main_scattering` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
