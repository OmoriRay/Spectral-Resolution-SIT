# Spectral Resolution SIT — Lean 4 for paper v2.0.0

This library checks 56 theorems covering selected arguments in Sections 4-10 of the paper. The 46 earlier results are joined by 10 theorems in `SpectralSIT/V2Extensions.lean`. The package uses Lean 4.37.1, its bundled `Std` library and Lake 5.0.0. The manifest has no external dependencies.

## Reproduce offline

Use the pinned toolchain from this directory. Import `SpectralSIT` to use the results.

```sh
lake clean
lake build
lake env lean SpectralSIT/Audit.lean
rg --hidden --no-ignore -n -g '*.lean' 'sorry|admit|axiom ' .
```

The first three commands exited with code 0 on Windows. The last command returned 1, meaning no matches. The clean build emitted the audit lines below and ended with `Build completed successfully (2 jobs).` All seven library modules produced fresh compiled files. Warnings are treated as errors.

On Windows the library uses Lake's module ordering and calls the pinned Lean compiler with inherited output. This avoids a process capture failure on restricted Windows hosts. Each build checks every module and propagates compiler failure. Other platforms use Lake's built-in library build. GitHub Actions was not run.

## New theorems in paper v2.0.0

| Paper | Theorems in `SpectralSIT.V2Extensions` | Verified result |
| --- | --- | --- |
| Section 6 | `gram_inv_error`, `gram_inv_norm_le_two`, `gram_inv_sub_id_le` | For a left inverse H of G, ‖H − I‖ ≤ ‖H‖ ‖G − I‖. If ‖G − I‖ ≤ 1/2, then ‖H‖ ≤ 2 and ‖H − I‖ ≤ 2 ‖G − I‖. |
| Theorem A, Section 7 | `no_bounded_minimizer`, `minimizing_diameter_unbounded`, `strictly_positive_outside_zeros` | For nonzero data, every feasible profile of finite diameter has energy strictly above D(c). Every minimizing sequence eventually exceeds each positive diameter bound. When D(c) = 0, each such profile has positive energy. |
| Theorem B1, Section 8 | `spectral_error_decomposition` | Given D(c) ≤ D(P) ≤ E(P), the total error E(P) − D(c) equals the sum of E(P) − D(P) and D(P) − D(c). Each term lies between zero and the total error. |
| Theorem C1, Section 10 | `dual_phase_parallelogram`, `dual_phase_lag_identity`, `dual_phase_lag_sum` | The squared moduli of the sum and difference cancel the cross terms. The squared dot product plus the squared determinant equals the product of squared lengths. For a unit starting phase, the two lag products sum to the cosine of the shift. |

`BoundedSupportGap` requires one positive constant κ for each positive bound A, uniform over all feasible profiles of diameter at most A. The sequence proof takes ε = κ ‖c‖² after fixing A. A profile can include a width parameter, so the same argument covers varying widths when the gap is uniform in width. No positive lower bound on the diameter is needed.

`OperatorSeminorm` records nonnegativity, normalization at the identity, invariance under negation, the triangle inequality and submultiplicativity on a possibly noncommutative ring. The proof uses H G = I and derives the bounds without a series expansion. Invertibility and the initial estimate on G remain inputs. The scalar field uses the same `Lean.Grind` order and field laws as the earlier modules.

The sampling estimate behind the gap, analytic window decay rates, Fourier and trigonometric representations of the scan, and measure recovery in Section 11 remain outside these proofs.

## Earlier results and proof boundaries

| File | Verified result | Explicit input |
| --- | --- | --- |
| `SpectralSIT/Basic.lean` | Complex conjugation, squared modulus, sums and monotonicity | Standard field and order laws. Natural lengths use an Archimedean condition proved for Rat. |
| `SpectralSIT/BasisInvariance.lean` | Entrywise orthogonality implies the scaled norm identity in every dimension. Swapping the first two coordinates of the first unit vector in dimension four changes its first coordinate from 1 to 0. | No coordinate invariance assumption. |
| `SpectralSIT/ConjugationGram.lean` | Finite reindexing gives commutation with J. The inverse preserves the fixed space bijectively. Conjugate symmetry characterizes feasibility. Time-dependent scalar bases preserve every positive-degree projection. | Invertibility, the trial evaluation law, reality and angular projection laws. |
| `SpectralSIT/VariationalPrinciple.lean` §5 | Arbitrary finite sets embed into symmetric ones. The full sum bounds the character sum and is bounded by energy. The directed finite sums converge. | `SITFramework` supplies the finite comparison with a length error. Each block has a nonnegative weight representing r/(2d). |
| Same file, §6 | Exact greatest lower bounds at fixed width and over width suprema. `gram_variational` constructs the model with exact constraints and a weighted quadratic value. | `RegularEnergyModel` uses a common trial for all widths. `GramFamily` supplies the finite comparison, Gram evaluation, trial cost and coefficient perturbation estimates. |
| Same file, §9 | Two distinct signed observations contribute exactly r. The bound holds at variable widths. The sequence determines r uniquely, and a sample recovers it for positive L beyond both the validity threshold and 2C. | `WaveData` supplies amplitude, conjugacy, comparison estimates and the analytic ratio bound. Integer recovery itself only uses the error inequality. |

`OrderComplete` is the least-upper-bound property. It is required when constructing infinite sums and actual width suprema. No completeness instance is assumed for Rat. The ceiling formulation also handles unbounded profiles. The upstream analytic estimates, construction of the restriction system and the RH manuscript are outside this formalization.

## Complete theorem inventory and audit output

The 56 lines below are the verbatim output of `lake env lean SpectralSIT/Audit.lean`. The order follows Basic (11), ConjugationGram (11), BasisInvariance (7), VariationalPrinciple (17) and V2Extensions (10). Three proofs use no axioms. All other dependencies are among Lean's standard `propext`, `Classical.choice` and `Quot.sound`.

```text
'SpectralSIT.Complex.conj_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.Complex.conj_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.Complex.conj_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.total_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.total_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.total_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.total_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.Complex.normSq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.total_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.total_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.total_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.J_involution' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.J_antilinear' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.fixed_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.reflection_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.conj_total' depends on axioms: [propext]
'SpectralSIT.gram_commutes' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.inverse_commutes' does not depend on any axioms
'SpectralSIT.fixed_mutual_inverses' does not depend on any axioms
'SpectralSIT.inverse_fixed_bijective' does not depend on any axioms
'SpectralSIT.feasible_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.base_shift' depends on axioms: [Quot.sound]
'SpectralSIT.dot_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.dot_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.delta_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.transpose_left_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.orthogonal_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.basis_invariance' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.coordinate_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.beyond' depends on axioms: [propext]
'SpectralSIT.remove_error' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.finite_support' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.symmetric_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.finite_to_infinite' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.sums_converge' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.block_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.spectral_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.RegularEnergyModel.uniform_squeeze' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.RegularEnergyModel.variational_principle' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.gram_variational' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.half_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.recover_integer' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.multiplicity_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.signed_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.wave_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.varying_width' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.dual_phase_parallelogram' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.dual_phase_lag_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.dual_phase_lag_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.no_bounded_minimizer' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.minimizing_diameter_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.strictly_positive_outside_zeros' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.spectral_error_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.gram_inv_error' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.gram_inv_norm_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralSIT.gram_inv_sub_id_le' depends on axioms: [propext, Classical.choice, Quot.sound]
```
