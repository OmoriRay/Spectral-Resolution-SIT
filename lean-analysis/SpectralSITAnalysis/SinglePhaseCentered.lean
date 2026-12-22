module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Tactic.Ring

/-! # Centered single-phase cancellation -/

public section

namespace SpectralSITAnalysis
open Real

theorem centered_single_phase_sq_eq_dual_phase (x y : ℝ) :
    2 * (((x + y) * cos (π / 4) / 2)^2 +
         ((x - y) * sin (π / 4) / 2)^2) =
    ((x + y) / 2)^2 + ((x - y) / 2)^2 := by
  rw [cos_pi_div_four, sin_pi_div_four]
  have hs : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ring_nf
  simp only [hs]
  ring

theorem centered_single_phase_reflected_lag (x y : ℝ) :
    cos (x + π / 4) * cos (y + π / 4) +
    cos (-y + π / 4) * cos (-x + π / 4) = cos (x - y) := by
  rw [cos_sub]
  simp only [cos_add, cos_neg, sin_neg, cos_pi_div_four, sin_pi_div_four]
  have hs : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ring_nf
  simp only [hs]
  ring

end SpectralSITAnalysis
