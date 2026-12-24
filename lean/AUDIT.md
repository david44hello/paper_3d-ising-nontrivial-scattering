# Kernel axiom audit

Lean reported dependencies for 34 distinct declarations in 34 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `IsingNontrivialScattering.cor_lszangles` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.interfaces_nonvacuous` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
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
| `IsingNontrivialScattering.sec2_cylinder_exhaustion_gap` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.sec2_dyadic_count_and_sampling` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.sec2_multiparticle_kinematics` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.sec2_odd_quadruple_threshold` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.sec2_random_current_switching_eq22` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.sec2_twisted_trace_doubling` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.sec3_filter_poly_properties` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.sec3_pair_coords_geometry` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.sec4_lattice_weighted_eq44` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.sec4_volume_limit_fourrows` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.sec4_yukawa_pole_and_limit` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.sec5_pair_small_and_ct` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.sec5_two_regime_decay` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.sec6_boost_kinematics` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.sec6_boundary_continuation` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.sec6_cook_source_core` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.sec6_disjoint_arcs_exist` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.sec6_halfline_pole_asymptotics` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.sec6_iterated_pole_asymptotics` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.sec6_lsz_kernel_onshell` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.sec6_subthreshold_boost_and_cauchy` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingNontrivialScattering.thm_main_scattering` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
