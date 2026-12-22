# Spectral SIT Analysis

This Lean 4 library formalizes real-analysis results for spectral windows using Mathlib4.
It covers phase cancellation, sinc bounds, decay with a varying exponent, and energy
bounds for continuous windows. The Fourier estimate also handles complex amplitudes.

As of December 22, 2026 (v5.0.0), these 27 Mathlib4 results and the 56 zero-dependency abstract results
in `../lean` give 83 audited Lean 4 theorems. Import `SpectralSITAnalysis`
to use all 27 analysis theorems. Their names below omit the
`SpectralSITAnalysis.` namespace prefix.

## DualPhaseSinc

The two phases combine into a function of the lag alone. The sinc convention is
`sin(x) / x` away from zero.

| Theorem | Result |
| --- | --- |
| `dual_phase_trig_lag` | The sum of the cosine and sine products at times `t` and `t + x` equals `cos(tau * x)` at angular frequency `tau`. |
| `sinc_zero` | The value at zero is one. |
| `sinc_neg` | The sinc function is even. |
| `sinc_sq_nonneg` | The squared sinc is nonnegative. |
| `sinc_sq_le_one` | The squared sinc is at most one. |
| `sinc_sq_le_inv_sq` | For nonzero `x`, the squared sinc is at most `1 / x^2`. |
| `continuous_sinc` | The sinc function is continuous on the real line. |

## SinglePhaseCentered

| Theorem | Result |
| --- | --- |
| `centered_single_phase_sq_eq_dual_phase` | Twice the centered square at phase pi/4 equals the dual-phase sum. |
| `centered_single_phase_reflected_lag` | Reflected cosine products sum to the cosine of the lag. |

## CrossKernelAndPairs

The eight results concern the explicit cross-kernel, a threshold
inequality and finite weighted pairs. The kernel and the weight are both
defined as one at zero. Distinct ordinates form a finite set, and each
multiplicity is carried by its weight. Off-diagonal pairs are ordered.

| Theorem | Result |
| --- | --- |
| `crossKernel_zero` | The value at zero is one. |
| `crossKernel_neg` | The cross-kernel is even. |
| `crossKernel_two_sided` | The kernel is between 4/5 and 9 times the pair weight, which equals one for `abs z <= 1` and `1/z^2` otherwise. |
| `crossKernel_pos` | The kernel is strictly positive on the real line. |
| `positivePart_scan_sandwich` | Bounds the positive-part threshold error for a nonnegative peak sum, tail, observation error bound and threshold. |
| `cell_mass_shift_le_sq` | The sum of products with an integer translate is at most the sum of squares for a sequence supported on a finite set of cells. |
| `pair_tail_le_local_mass` | For nonnegative weights, positive scale and radius at least one, the weighted sum lies between local mass divided by radius squared and local mass plus 6 times the sum of diagonal and local mass divided by radius squared. |
| `pair_small_iff_all_fixed_radii` | For sequences with positive scales and eventually positive square mass, normalized weighted pairs vanish exactly when normalized local pairs vanish at every fixed radius at least one. |

Smaller fixed radii follow by monotonicity. The Fourier overlap calculation,
the full scan converse, arithmetic estimates and SIT energy arguments remain
paper proofs.

## VaryingPower

The definition `p_seq L = 1 + 1 / sqrt(log(2 + L))` uses the natural logarithm.
All limits below are taken as the real variable `L` tends to positive infinity.

| Theorem | Result |
| --- | --- |
| `p_seq_gt_one` | For positive `L`, the exponent exceeds one. |
| `sqrt_log_tendsto_atTop` | The denominator `sqrt(log(2 + L))` tends to infinity. |
| `p_seq_tendsto_one` | The exponent tends to one. |
| `varying_power_background_tendsto_zero` | For positive `C`, the product `L * (C / L) ^ (p_seq L)` tends to zero. |
| `varying_power_factor_tendsto_one` | For positive `B`, the factor `(2 * B) ^ (p_seq L - 1)` tends to one. |

## SmoothWindowCauchySchwarz

Continuity suffices for these estimates. The strict energy bound uses the value at
the left endpoint to show that the squared deviation from one has positive integral.

| Theorem | Result |
| --- | --- |
| `integral_sq_deviation` | Expands the integral of `(f - c)^2` on an oriented interval into the integrals of `f^2` and `f` plus a constant term. |
| `interval_cauchy_schwarz_sq_of_le` | For `a <= b`, the square of the integral of a real function is at most `(b - a)` times the integral of its square. |
| `interval_cauchy_schwarz_sq` | Specializes the preceding inequality to the unit interval. |
| `smooth_window_l2_gt_one` | A real window on the unit interval with integral one and value zero at zero has integral of its square strictly greater than one. |
| `bounded_support_fourier_le_l2` | At any real frequency, the squared norm of the Fourier integral over an ordered interval is at most the interval length times the integral of the squared amplitude norm. |

## Verification

With Lean and Lake available through Elan, run both commands from `lean-analysis`.
The project pins Lean in `lean-toolchain` and records dependency revisions in
`lake-manifest.json`.

```sh
lake build
lake env lean SpectralSITAnalysis/Audit.lean
```

The audit imports the library and runs `#print axioms` for each theorem.
Expect 27 reports, each listing only `propext`, `Classical.choice`, and `Quot.sound`.
