module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

/-! # Window energy and Fourier evaluation on bounded intervals -/

public section

namespace SpectralSITAnalysis

/-- Expand the squared deviation from a constant before choosing the mean. -/
theorem integral_sq_deviation {f : ℝ → ℝ} (hf : Continuous f) (a b c : ℝ) :
    (∫ x in a..b, (f x - c) ^ 2) =
      (∫ x in a..b, f x ^ 2) - 2 * c * (∫ x in a..b, f x) + (b - a) * c ^ 2 := by
  have hsq : IntervalIntegrable (fun x => f x ^ 2) MeasureTheory.volume a b :=
    (hf.pow 2).intervalIntegrable a b
  have hlin : IntervalIntegrable (fun x => 2 * c * f x) MeasureTheory.volume a b :=
    (continuous_const.mul hf).intervalIntegrable a b
  have expand (x : ℝ) : (f x - c) ^ 2 = f x ^ 2 - 2 * c * f x + c ^ 2 := by ring
  simp_rw [expand]
  rw [intervalIntegral.integral_add (hsq.sub hlin) intervalIntegrable_const,
    intervalIntegral.integral_sub hsq hlin, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul]

/-- Cauchy-Schwarz against the constant function on an ordered interval. -/
theorem interval_cauchy_schwarz_sq_of_le {f : ℝ → ℝ} (hf : Continuous f)
    {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, f x) ^ 2 ≤ (b - a) * ∫ x in a..b, f x ^ 2 := by
  rcases hab.eq_or_lt with rfl | h
  · simp
  let m := (∫ x in a..b, f x) / (b - a)
  have hm : (∫ x in a..b, f x) = m * (b - a) :=
    (div_mul_cancel₀ _ (sub_pos.mpr h).ne').symm
  have hv : 0 ≤ ∫ x in a..b, (f x - m) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall h.le (fun x => sq_nonneg _)
  rw [integral_sq_deviation hf, hm] at hv
  rw [hm]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h.le) hv]

theorem interval_cauchy_schwarz_sq {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    (∫ x in (0 : ℝ)..1, ψ x) ^ 2 ≤ ∫ x in (0 : ℝ)..1, ψ x ^ 2 := by
  simpa using interval_cauchy_schwarz_sq_of_le hψ (show (0 : ℝ) ≤ 1 from zero_le_one)

/-- The endpoint value forces a strictly positive deviation from the unit mean. -/
theorem smooth_window_l2_gt_one {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hmass : (∫ x in (0 : ℝ)..1, ψ x) = 1) (hzero : ψ 0 = 0) :
    1 < ∫ x in (0 : ℝ)..1, ψ x ^ 2 := by
  have hv : 0 < ∫ x in (0 : ℝ)..1, (ψ x - 1) ^ 2 :=
    intervalIntegral.integral_pos zero_lt_one ((hψ.sub continuous_const).pow 2).continuousOn
      (fun x _ => sq_nonneg _) ⟨0, by simp, by simp [hzero]⟩
  rw [integral_sq_deviation hψ, hmass] at hv
  linarith

/-- The Fourier phase has unit norm at every real frequency. -/
theorem bounded_support_fourier_le_l2 {a : ℝ → ℂ} (ha : Continuous a)
    {t₁ t₂ : ℝ} (hlen : 0 ≤ t₂ - t₁) (u : ℝ) :
    ‖∫ t in t₁..t₂, a t * Complex.exp (-Complex.I * u * t)‖ ^ 2 ≤
      (t₂ - t₁) * ∫ t in t₁..t₂, ‖a t‖ ^ 2 := by
  have hle := sub_nonneg.mp hlen
  refine le_trans ?_ (interval_cauchy_schwarz_sq_of_le ha.norm hle)
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (intervalIntegral.norm_integral_le_integral_norm hle).trans_eq ?_
  simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]

end SpectralSITAnalysis
