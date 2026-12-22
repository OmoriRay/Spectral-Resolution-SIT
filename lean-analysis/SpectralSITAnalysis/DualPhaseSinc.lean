module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! # Dual-phase cancellation and bounds for the rectangular window -/

public section

namespace SpectralSITAnalysis

/-- Combining the two phases eliminates the initial time. -/
theorem dual_phase_trig_lag (τ t x : ℝ) :
    Real.cos (τ * t) * Real.cos (τ * (t + x)) +
      Real.sin (τ * t) * Real.sin (τ * (t + x)) = Real.cos (τ * x) := by
  rw [← Real.cos_sub, mul_add, sub_add_cancel_left, Real.cos_neg]

theorem sinc_zero : Real.sinc 0 = 1 := Real.sinc_zero

theorem sinc_neg (x : ℝ) : Real.sinc (-x) = Real.sinc x := Real.sinc_neg x

theorem sinc_sq_nonneg (x : ℝ) : 0 ≤ Real.sinc x ^ 2 := sq_nonneg _

theorem sinc_sq_le_one (x : ℝ) : Real.sinc x ^ 2 ≤ 1 :=
  (sq_le_one_iff_abs_le_one _).mpr (Real.abs_sinc_le_one x)

theorem sinc_sq_le_inv_sq {x : ℝ} (hx : x ≠ 0) : Real.sinc x ^ 2 ≤ (x ^ 2)⁻¹ := by
  rw [Real.sinc_of_ne_zero hx, div_pow, ← one_div]
  exact div_le_div_of_nonneg_right (Real.sin_sq_le_one x) (sq_nonneg x)

theorem continuous_sinc : Continuous Real.sinc := Real.continuous_sinc

end SpectralSITAnalysis
