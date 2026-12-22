module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # The varying exponent and decay of the background term -/

@[expose] public section

open Filter Topology

namespace SpectralSITAnalysis

noncomputable def p_seq (L : ℝ) : ℝ := 1 + 1 / Real.sqrt (Real.log (2 + L))

theorem p_seq_gt_one {L : ℝ} (hL : 0 < L) : 1 < p_seq L := by
  have hlog : 0 < Real.log (2 + L) := Real.log_pos (by linarith)
  exact lt_add_of_pos_right _ (one_div_pos.mpr (Real.sqrt_pos.2 hlog))

theorem sqrt_log_tendsto_atTop :
    Tendsto (fun L : ℝ => Real.sqrt (Real.log (2 + L))) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_log_atTop.comp (tendsto_const_nhds.add_atTop tendsto_id))

theorem p_seq_tendsto_one : Tendsto p_seq atTop (𝓝 1) := by
  unfold p_seq
  simpa only [Pi.inv_apply, one_div, add_zero] using
    sqrt_log_tendsto_atTop.inv_tendsto_atTop.const_add 1

/-- For large lengths, the logarithm of the denominator is at least
half the square root of the shifted logarithm. -/
theorem varying_power_background_tendsto_zero {C : ℝ} (hC : 0 < C) :
    Tendsto (fun L : ℝ => L * (C / L) ^ p_seq L) atTop (𝓝 0) := by
  have hratio : Tendsto (fun L : ℝ => Real.log L / Real.sqrt (Real.log (2 + L)))
      atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (sqrt_log_tendsto_atTop.atTop_div_const
      (show (0 : ℝ) < 2 by norm_num))
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with L hL
    have hlog : 0 < Real.log (2 + L) := Real.log_pos (by linarith)
    have hbound := Real.log_le_log (show 0 < 2 + L by linarith)
      (show 2 + L ≤ L ^ 2 by nlinarith)
    rw [Real.log_pow, Nat.cast_ofNat] at hbound
    rw [le_div_iff₀ (Real.sqrt_pos.2 hlog)]
    nlinarith [Real.sq_sqrt hlog.le]
  have hnum := ((Real.continuous_const_rpow hC.ne').tendsto 1).comp p_seq_tendsto_one
  refine (hnum.div_atTop (Real.tendsto_exp_atTop.comp hratio)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  simp only [Function.comp_apply]
  rw [Real.div_rpow hC.le hL.le, ← mul_div_assoc, p_seq, Real.rpow_add hL,
    Real.rpow_one, mul_div_mul_left _ _ hL.ne', Real.rpow_def_of_pos hL, mul_one_div]

theorem varying_power_factor_tendsto_one {B : ℝ} (hB : 0 < B) :
    Tendsto (fun L : ℝ => (2 * B) ^ (p_seq L - 1)) atTop (𝓝 1) := by
  have hbase : 2 * B ≠ 0 := by positivity
  simpa only [Function.comp_def, sub_self, Real.rpow_zero] using
    ((Real.continuous_const_rpow hbase).tendsto (1 - 1)).comp (p_seq_tendsto_one.sub_const 1)

end SpectralSITAnalysis
