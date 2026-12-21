# Spectral Resolution SIT — Lean 4

This library checks the abstract algebra, order arguments and multiplicity recovery in §§4–7 of the accompanying paper. It uses Lean 4.37.1 and its bundled `Std` and Lake. The manifest has no dependencies.

## Reproduce offline

Use the pinned toolchain from this directory. Import `SpectralSIT` to use the results.

```sh
lake clean
lake build
lake env lean SpectralSIT/Audit.lean
rg --hidden --no-ignore -n -g '*.lean' 'sorry|admit|axiom ' .
```

The first three commands exited with code 0 on Windows. The last command returned 1, meaning no matches. The clean build emitted the audit lines below and ended with `Build completed successfully (2 jobs).` All six library modules produced fresh compiled files. Warnings are treated as errors.

On Windows the library uses Lake's module ordering and calls the pinned Lean compiler with inherited output. This avoids a process capture failure on restricted Windows hosts. Each build checks every module and propagates compiler failure. Other platforms use Lake's built-in library build. GitHub Actions was not run.

## Proof boundaries

| File | Verified result | Explicit input |
| --- | --- | --- |
| `SpectralSIT/Basic.lean` | Complex conjugation, squared modulus, sums and monotonicity | Standard field and order laws. Natural lengths use an Archimedean condition proved for Rat. |
| `SpectralSIT/BasisInvariance.lean` | Entrywise orthogonality implies the scaled norm identity in every dimension. Swapping the first two coordinates of the first unit vector in dimension four changes its first coordinate from 1 to 0. | No coordinate invariance assumption. |
| `SpectralSIT/ConjugationGram.lean` | Finite reindexing gives commutation with J. The inverse preserves the fixed space bijectively. Conjugate symmetry characterizes feasibility. Time-dependent scalar bases preserve every positive-degree projection. | Invertibility, the trial evaluation law, reality and angular projection laws. |
| `SpectralSIT/VariationalPrinciple.lean` §5 | Arbitrary finite sets embed into symmetric ones. The full sum bounds the character sum and is bounded by energy. The directed finite sums converge. | `SITFramework` supplies the finite comparison with a length error. Each block has a nonnegative weight representing r/(2d). |
| Same file, §6 | Exact greatest lower bounds at fixed width and over width suprema. `gram_variational` constructs the model with exact constraints and a weighted quadratic value. | `RegularEnergyModel` uses a common trial for all widths. `GramFamily` supplies the finite comparison, Gram evaluation, trial cost and coefficient perturbation estimates. |
| Same file, §7 | Two distinct signed observations contribute exactly r. The bound holds at variable widths. The sequence determines r uniquely, and a sample recovers it for positive L beyond both the validity threshold and 2C. | `WaveData` supplies amplitude, conjugacy, comparison estimates and the analytic ratio bound. Integer recovery itself only uses the error inequality. |

`OrderComplete` is the least-upper-bound property. It is required when constructing infinite sums and actual width suprema. No completeness instance is assumed for Rat. The ceiling formulation also handles unbounded profiles. The upstream analytic estimates, construction of the restriction system and the RH manuscript are outside this formalization.

## Complete theorem inventory and audit output

The 46 lines below are the verbatim output of `lake env lean SpectralSIT/Audit.lean`. The order follows Basic, ConjugationGram, BasisInvariance and VariationalPrinciple.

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
```
