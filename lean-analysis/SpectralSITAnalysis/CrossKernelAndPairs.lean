module

public import SpectralSITAnalysis.DualPhaseSinc
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! # Cross-kernel bounds and the fixed-radius criterion for weighted pairs -/

public section

namespace SpectralSITAnalysis

open Finset Filter Topology

@[expose] noncomputable def crossKernel (z : ℝ) : ℝ :=
  if z = 0 then 1 else 6 * (1 - Real.sinc z) / z ^ 2

@[expose] noncomputable def pairWeight (z : ℝ) : ℝ :=
  if |z| ≤ 1 then 1 else (z ^ 2)⁻¹

theorem crossKernel_zero : crossKernel 0 = 1 := by simp [crossKernel]

theorem crossKernel_neg (z : ℝ) : crossKernel (-z) = crossKernel z := by
  simp [crossKernel]

-- Integrate the cubic lower bound for sine twice by monotonicity.
private theorem sin_upper {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have hc (t : ℝ) (ht : 0 ≤ t) : Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
    let f := fun y : ℝ => 1 - y ^ 2 / 2 + y ^ 4 / 24 - Real.cos y
    have hd (y : ℝ) : HasDerivAt f (-y + y ^ 3 / 6 + Real.sin y) y := by
      unfold f
      convert ((((hasDerivAt_id' y).pow 2).div_const 2).const_sub 1 |>.add
        (((hasDerivAt_id' y).pow 4).div_const 24)).sub (Real.hasDerivAt_cos y) using 1
      ring
    have hm : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici _) (fun y _ => (hd y).continuousAt.continuousWithinAt)
        (fun y _ => (hd y).differentiableAt.differentiableWithinAt) (by
          intro y hy
          rw [(hd y).deriv]
          linarith [Real.sin_ge_sub_cube (show 0 ≤ y from interior_subset hy)])
    have h := hm ((show (0 : ℝ) ≤ 0 from le_rfl)) ht ht
    simp [f] at h
    linarith
  let g := fun y : ℝ => y - y ^ 3 / 6 + y ^ 5 / 120 - Real.sin y
  have hd (y : ℝ) : HasDerivAt g (1 - y ^ 2 / 2 + y ^ 4 / 24 - Real.cos y) y := by
    unfold g
    convert (((hasDerivAt_id' y).sub (((hasDerivAt_id' y).pow 3).div_const 6)).add
      (((hasDerivAt_id' y).pow 5).div_const 120)).sub (Real.hasDerivAt_sin y) using 1
    ring
  have hm : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici _) (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) (by
        intro y hy
        rw [(hd y).deriv]
        exact sub_nonneg.mpr (hc y (interior_subset hy)))
  have h := hm (show (0 : ℝ) ≤ 0 from le_rfl) hx hx
  simpa [g, sub_nonneg] using h

private theorem cross_bounds_pos {z : ℝ} (hz : 0 < z) :
    4 / 5 * pairWeight z ≤ crossKernel z ∧ crossKernel z ≤ 9 * pairWeight z := by
  rw [crossKernel, ite_eq_right hz.ne', Real.sinc_of_ne_zero hz.ne', pairWeight, abs_of_pos hz]
  by_cases h : z ≤ 2
  · have hb : 4 / 5 ≤ 6 * (1 - Real.sin z / z) / z ^ 2 ∧
        6 * (1 - Real.sin z / z) / z ^ 2 ≤ 1 := by
      constructor
      · field_simp
        nlinarith [sin_upper hz.le, mul_nonneg (show 0 ≤ 4 - z ^ 2 by nlinarith)
          (pow_nonneg hz.le 3)]
      · field_simp
        linarith [Real.sin_ge_sub_cube hz.le]
    split
    · constructor <;> linarith [hb.1, hb.2]
    · constructor
      · exact le_trans (by field_simp; nlinarith) hb.1
      · exact hb.2.trans (by field_simp; nlinarith)
  · rw [ite_eq_right (by linarith)]
    constructor <;> field_simp <;> linarith [Real.sin_le_one z, Real.neg_one_le_sin z]

theorem crossKernel_two_sided (z : ℝ) :
    (4 / 5 : ℝ) * pairWeight z ≤ crossKernel z ∧ crossKernel z ≤ 9 * pairWeight z := by
  rcases lt_trichotomy z 0 with h | h | h
  · simpa only [crossKernel_neg, pairWeight, abs_neg, neg_sq] using cross_bounds_pos (neg_pos.mpr h)
  · subst z
    norm_num [crossKernel_zero, pairWeight]
  · exact cross_bounds_pos h

theorem crossKernel_pos (z : ℝ) : 0 < crossKernel z := by
  apply lt_of_lt_of_le _ (crossKernel_two_sided z).1
  unfold pairWeight
  split
  · norm_num
  · have : z ≠ 0 := by rintro rfl; simp_all
    positivity

theorem positivePart_scan_sandwich (n r e eps x : ℝ) (hn : 0 ≤ n) (hr : 0 ≤ r)
    (_he : 0 ≤ e) (_heps : 0 ≤ eps) (hl : n + r ≤ x) (hu : x ≤ n + r + e) :
    -min n eps ≤ max (x - eps) 0 - n ∧ max (x - eps) 0 - n ≤ r + max (e - eps) 0 := by
  constructor
  · rcases le_total n eps with h | h
    · rw [min_eq_left h]
      linarith [le_max_right (x - eps) 0]
    · rw [min_eq_right h]
      linarith [le_max_left (x - eps) 0]
  · rw [sub_le_iff_le_add]
    exact max_le (by linarith [le_max_left (e - eps) 0]) (by linarith [le_max_right (e - eps) 0])

/-- A shift cannot increase the autocorrelation of a finite mass distribution. -/
theorem cell_mass_shift_le_sq (J : Finset ℤ) (s : ℤ → ℝ)
    (hs : ∀ j, j ∉ J → s j = 0) (k : ℤ) :
    ∑ j ∈ J, s j * s (j + k) ≤ ∑ j ∈ J, (s j) ^ 2 := by
  have h : ∑ j ∈ J, s (j + k) ^ 2 ≤ ∑ j ∈ J, s j ^ 2 := by
    rw [← sum_image (f := fun j => s j ^ 2) (g := fun j => j + k)
      (fun _ _ _ _ h => add_right_cancel h)]
    apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_union_left (s₂ := J))
      (fun _ _ _ => sq_nonneg _))
    exact le_of_eq (sum_subset subset_union_right (fun j _ hj => by simp [hs j hj])).symm
  have hsum := sum_le_sum (s := J) (fun j _ =>
    show 2 * (s j * s (j + k)) ≤ s j ^ 2 + s (j + k) ^ 2 by nlinarith [sq_nonneg (s j - s (j + k))])
  rw [← mul_sum, sum_add_distrib] at hsum
  linarith

@[expose] noncomputable def squareMass (U : Finset ℝ) (r : ℝ → ℝ) : ℝ :=
  ∑ u ∈ U, r u ^ 2

@[expose] noncomputable def weightedPairs (U : Finset ℝ) (r : ℝ → ℝ) (L : ℝ) : ℝ :=
  ∑ u ∈ U, ∑ v ∈ U, if u ≠ v then r u * r v * pairWeight (L * (u - v)) else 0

@[expose] noncomputable def localPairs (U : Finset ℝ) (r : ℝ → ℝ) (L R : ℝ) : ℝ :=
  ∑ u ∈ U, ∑ v ∈ U, if u ≠ v ∧ L * |u - v| ≤ R then r u * r v else 0

private noncomputable def shiftedPairs (U : Finset ℝ) (r : ℝ → ℝ) (c : ℝ → ℤ) (k : ℤ) :=
  ∑ u ∈ U, ∑ v ∈ U, if c v = c u + k then r u * r v else 0

private theorem shifted_le (U : Finset ℝ) (r : ℝ → ℝ) (c : ℝ → ℤ) (k : ℤ) :
    shiftedPairs U r c k ≤ shiftedPairs U r c 0 := by
  let J := U.image c
  let s := fun j => ∑ u ∈ U, if c u = j then r u else 0
  have hs (j : ℤ) (hj : j ∉ J) : s j = 0 := by
    apply sum_eq_zero
    intro u hu
    exact ite_eq_right (fun h => hj (mem_image.mpr ⟨u, hu, h⟩))
  have he (a : ℤ) : shiftedPairs U r c a = ∑ j ∈ J, s j * s (j + a) := by
    simp only [s, sum_mul, ite_mul, zero_mul]
    rw [sum_comm (s := J)]
    apply sum_congr rfl
    intro u hu
    rw [sum_ite_eq, ite_eq_left (show c u ∈ J from mem_image_of_mem c hu), mul_sum]
    simp only [mul_ite, mul_zero]
  rw [he, he]
  simpa only [add_zero, sq] using cell_mass_shift_le_sq J s hs k

private noncomputable def cell (L R u : ℝ) : ℤ := ⌊L * u / R⌋

private theorem cell_gap {L R : ℝ} (hR : 0 < R) (u v : ℝ) :
    ((cell L R v : ℝ) - cell L R u - 1) * R < L * (v - u) := by
  have hv := (le_div_iff₀ hR).mp (Int.floor_le (L * v / R))
  have hu := (div_lt_iff₀ hR).mp (Int.lt_floor_add_one (L * u / R))
  unfold cell
  linarith

private theorem same_cell {L R u v : ℝ} (hL : 0 < L) (hR : 0 < R)
    (h : cell L R u = cell L R v) : L * |u - v| ≤ R := by
  rw [← abs_of_pos hL, ← abs_mul, abs_le]
  have a := cell_gap (L := L) hR u v
  have b := cell_gap (L := L) hR v u
  rw [h] at a b
  constructor <;> linarith

private theorem cell_square_le (U : Finset ℝ) (r : ℝ → ℝ) (hr : ∀ u ∈ U, 0 ≤ r u)
    {L R : ℝ} (hL : 0 < L) (hR : 0 < R) :
    shiftedPairs U r (cell L R) 0 ≤ squareMass U r + localPairs U r L R := by
  unfold shiftedPairs squareMass localPairs
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro u hu
  rw [← show (∑ v ∈ U, if u = v then r u ^ 2 else 0) = r u ^ 2 by
    rw [sum_ite_eq, ite_eq_left hu], ← sum_add_distrib]
  apply sum_le_sum
  intro v hv
  by_cases huv : u = v
  · subst v
    simp [sq]
  simp only [add_zero, ite_eq_right huv, zero_add]
  by_cases h : cell L R v = cell L R u
  · rw [ite_eq_left h, ite_eq_left (And.intro huv (same_cell hL hR h.symm))]
  · rw [ite_eq_right h]
    split
    · exact mul_nonneg (hr u hu) (hr v hv)
    · exact le_rfl

-- For shift k + 1, use 1 at k = 0 and 2 / (k * (k + 1)) thereafter.
private noncomputable def budget (k : ℕ) : ℝ := if k = 0 then 3 else 2 / k

private theorem budget_step (k : ℕ) :
    (if k = 0 then (1 : ℝ) else 1 / (k : ℝ) ^ 2) ≤ budget k - budget (k + 1) := by
  by_cases hk : k = 0
  · norm_num [budget, hk]
  simp only [budget, hk, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  have h : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  field_simp
  linarith

private noncomputable def charge (r : ℝ → ℝ) (c : ℝ → ℤ) (N : ℕ) (u v : ℝ) :=
  ∑ k ∈ range N, (budget k - budget (k + 1)) *
    (if c v = c u + (k + 1 : ℕ) then r u * r v else 0)

private theorem step_nonneg (k : ℕ) : 0 ≤ budget k - budget (k + 1) :=
  le_trans (by split <;> positivity) (budget_step k)

private theorem charge_nonneg {r : ℝ → ℝ} {u v : ℝ} (hu : 0 ≤ r u) (hv : 0 ≤ r v)
    (c : ℝ → ℤ) (N : ℕ) : 0 ≤ charge r c N u v := by
  apply sum_nonneg
  intro k _
  exact mul_nonneg (step_nonneg k) (by split <;> positivity)

private theorem charge_sum_le (U : Finset ℝ) (r : ℝ → ℝ) (c : ℝ → ℤ) (N : ℕ)
    (hr : ∀ u ∈ U, 0 ≤ r u) :
    ∑ u ∈ U, ∑ v ∈ U, charge r c N u v ≤ 3 * shiftedPairs U r c 0 := by
  have h0 : 0 ≤ shiftedPairs U r c 0 := by
    apply sum_nonneg
    intro u hu
    apply sum_nonneg
    intro v hv
    split
    · exact mul_nonneg (hr u hu) (hr v hv)
    · exact le_rfl
  calc
    _ = ∑ k ∈ range N, (budget k - budget (k + 1)) * shiftedPairs U r c (k + 1 : ℕ) := by
      unfold charge shiftedPairs
      simp only [mul_sum]
      rw [sum_comm (s := range N)]
      apply sum_congr rfl
      intro u _
      rw [sum_comm]
    _ ≤ ∑ k ∈ range N, (budget k - budget (k + 1)) * shiftedPairs U r c 0 :=
      sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (shifted_le U r c _) (step_nonneg k)
    _ ≤ _ := by
      rw [← sum_mul, sum_range_sub']
      exact mul_le_mul_of_nonneg_right (by
        have : 0 ≤ budget N := by unfold budget; split <;> positivity
        simpa [budget] using sub_le_self (budget 0) this) h0

private theorem far_charge {r : ℝ → ℝ} {L R u v : ℝ} (hu : 0 ≤ r u) (hv : 0 ≤ r v)
    (hL : 0 < L) (hR : 1 ≤ R) (hfar : R < L * |u - v|)
    (hlt : cell L R u < cell L R v) {N : ℕ}
    (hN : (cell L R v - cell L R u - 1).toNat ∈ range N) :
    r u * r v * pairWeight (L * (u - v)) ≤ charge r (cell L R) N u v / R ^ 2 := by
  let k := (cell L R v - cell L R u - 1).toNat
  have hk : cell L R v = cell L R u + (k + 1 : ℕ) := by unfold k; omega
  have hR0 : 0 < R := by linarith
  have hab : |L * (u - v)| = L * |u - v| := by rw [abs_mul, abs_of_pos hL]
  rw [pairWeight, ite_eq_right (by rw [hab]; linarith), le_div_iff₀ (by positivity : 0 < R ^ 2)]
  unfold charge
  apply le_trans _ (single_le_sum (f := fun i => (budget i - budget (i + 1)) *
    (if cell L R v = cell L R u + (i + 1 : ℕ) then r u * r v else 0))
      (fun i _ => mul_nonneg (step_nonneg i) (by split <;> positivity)) (show k ∈ range N from hN))
  rw [ite_eq_left hk, mul_assoc, mul_comm (r u * r v)]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg hu hv)
  apply le_trans _ (budget_step k)
  have hd : 0 < L * |u - v| := hR0.trans hfar
  rw [← sq_abs, hab, ← div_eq_inv_mul]
  split
  · exact (div_le_one (by positivity)).mpr (by gcongr)
  · have hg := cell_gap (L := L) hR0 u v
    rw [hk] at hg
    push_cast at hg
    have hb : (k : ℝ) * R ≤ L * |u - v| := by
      linarith [mul_le_mul_of_nonneg_left (neg_le_abs (u - v)) hL.le]
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow, mul_comm R]
    gcongr

private theorem weight_le_one (z : ℝ) : pairWeight z ≤ 1 := by
  unfold pairWeight
  split
  · exact le_rfl
  · rw [← one_div, ← sq_abs]
    exact (div_le_one (by have : 0 < |z| := by linarith
                          positivity)).mpr (by nlinarith)

private theorem weight_lower {z R : ℝ} (hR : 1 ≤ R) (hz : |z| ≤ R) :
    1 / R ^ 2 ≤ pairWeight z := by
  have hR0 : 0 < R := by linarith
  unfold pairWeight
  split
  · exact (div_le_one (by positivity)).mpr (by nlinarith)
  · have : 0 < |z| := by linarith
    rw [← one_div, ← sq_abs z]
    gcongr

private theorem weight_nonneg (z : ℝ) : 0 ≤ pairWeight z := by
  unfold pairWeight
  split <;> positivity

private theorem pair_upper (U : Finset ℝ) (r : ℝ → ℝ) (hr : ∀ u ∈ U, 0 ≤ r u)
    {L R : ℝ} (hL : 0 < L) (hR : 1 ≤ R) :
    weightedPairs U r L ≤ localPairs U r L R +
      (6 / R ^ 2) * (squareMass U r + localPairs U r L R) := by
  let c := cell L R
  obtain ⟨N, hN⟩ := exists_nat_subset_range
    ((U ×ˢ U).image fun p => (c p.2 - c p.1 - 1).toNat)
  have hmem (u v : ℝ) (hu : u ∈ U) (hv : v ∈ U) :
      (c v - c u - 1).toNat ∈ range N :=
    hN (mem_image.mpr ⟨(u, v), mem_product.mpr ⟨hu, hv⟩, rfl⟩)
  have hR0 : 0 < R := by linarith
  let A := charge r c N
  have ha (u v : ℝ) (hu : u ∈ U) (hv : v ∈ U) : 0 ≤ A u v / R ^ 2 :=
    div_nonneg (charge_nonneg (hr u hu) (hr v hv) c N) (sq_nonneg R)
  calc
    _ ≤ localPairs U r L R + ((∑ u ∈ U, ∑ v ∈ U, A u v / R ^ 2) +
        (∑ u ∈ U, ∑ v ∈ U, A v u / R ^ 2)) := by
      unfold weightedPairs localPairs
      simp only [← sum_add_distrib]
      apply sum_le_sum
      intro u hu
      apply sum_le_sum
      intro v hv
      have hp := mul_nonneg (hr u hu) (hr v hv)
      have h1 := ha u v hu hv
      have h2 := ha v u hv hu
      by_cases huv : u = v
      · subst v
        simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add]
        exact add_nonneg h1 h2
      rw [ite_eq_left huv]
      by_cases hd : L * |u - v| ≤ R
      · rw [ite_eq_left (And.intro huv hd)]
        exact le_add_of_le_of_nonneg (mul_le_of_le_one_right hp (weight_le_one _)) (add_nonneg h1 h2)
      rw [ite_eq_right (fun h => hd h.2), zero_add]
      rcases lt_trichotomy (c u) (c v) with h | h | h
      · exact le_add_of_le_of_nonneg
          (far_charge (hr u hu) (hr v hv) hL hR (lt_of_not_ge hd) h (hmem u v hu hv)) h2
      · exact (hd (same_cell hL hR0 h)).elim
      · have t := far_charge (hr v hv) (hr u hu) hL hR
          (by rw [abs_sub_comm]; exact lt_of_not_ge hd) h (hmem v u hv hu)
        rw [mul_comm (r v), ← neg_sub u v, mul_neg, show ∀ z, pairWeight (-z) = pairWeight z by
          intro z; simp [pairWeight]] at t
        exact le_add_of_nonneg_of_le h1 t
    _ ≤ _ := by
      apply add_le_add_right
      rw [sum_comm (f := fun u v => A v u / R ^ 2)]
      simp only [div_eq_mul_inv, ← sum_mul]
      have hb := (charge_sum_le U r c N hr).trans
        (mul_le_mul_of_nonneg_left (cell_square_le U r hr hL hR0) (by norm_num))
      change (∑ u ∈ U, ∑ v ∈ U, A u v) ≤ _ at hb
      rw [← add_mul, mul_right_comm (6 : ℝ), ← div_eq_mul_inv, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Ordered off-diagonal pairs, with both orientations included in the tail. -/
theorem pair_tail_le_local_mass (U : Finset ℝ) (r : ℝ → ℝ) (hr : ∀ u ∈ U, 0 ≤ r u)
    (L R : ℝ) (hL : 0 < L) (hR : 1 ≤ R) :
    (1 / R ^ 2) * localPairs U r L R ≤ weightedPairs U r L ∧
    weightedPairs U r L ≤ localPairs U r L R +
      (6 / R ^ 2) * (squareMass U r + localPairs U r L R) := by
  refine ⟨?_, pair_upper U r hr hL hR⟩
  unfold localPairs weightedPairs
  simp only [mul_sum]
  apply sum_le_sum
  intro u hu
  apply sum_le_sum
  intro v hv
  have hp := mul_nonneg (hr u hu) (hr v hv)
  split
  · next h =>
      rw [ite_eq_left h.1, mul_comm]
      exact mul_le_mul_of_nonneg_left (weight_lower hR (by rw [abs_mul, abs_of_pos hL]; exact h.2)) hp
  · rw [mul_zero]
    split
    · exact mul_nonneg hp (weight_nonneg _)
    · exact le_rfl

private theorem local_nonneg (U : Finset ℝ) (r : ℝ → ℝ) (hr : ∀ u ∈ U, 0 ≤ r u)
    (L R : ℝ) : 0 ≤ localPairs U r L R := by
  apply sum_nonneg
  intro u hu
  apply sum_nonneg
  intro v hv
  split
  · exact mul_nonneg (hr u hu) (hr v hv)
  · exact le_rfl

/-- Vanishing normalized pair weight is equivalent to vanishing at every fixed radius. -/
theorem pair_small_iff_all_fixed_radii (U : ℕ → Finset ℝ) (r : ℕ → ℝ → ℝ) (L : ℕ → ℝ)
    (hr : ∀ n, ∀ u ∈ U n, 0 ≤ r n u) (hL : ∀ n, 0 < L n)
    (hN : ∀ᶠ n in atTop, 0 < squareMass (U n) (r n)) :
    Tendsto (fun n => weightedPairs (U n) (r n) (L n) / squareMass (U n) (r n)) atTop (𝓝 0) ↔
      ∀ R : ℝ, 1 ≤ R → Tendsto
        (fun n => localPairs (U n) (r n) (L n) R / squareMass (U n) (r n)) atTop (𝓝 0) := by
  constructor
  · intro h R hR
    have hR0 : 0 < R := by linarith
    have ht := h.const_mul (R ^ 2)
    rw [mul_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · filter_upwards [hN] with n hn
      exact div_nonneg (local_nonneg _ _ (hr n) _ _) hn.le
    · filter_upwards [hN] with n hn
      have hb := (pair_tail_le_local_mass _ _ (hr n) _ R (hL n) hR).1
      rw [one_div, inv_mul_le_iff₀ (by positivity : 0 < R ^ 2)] at hb
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hb hn.le
  · intro h
    apply Metric.tendsto_nhds.mpr
    intro eps he
    let R := 1 + 6 / eps
    have hR : 1 ≤ R := le_add_of_nonneg_right (by positivity)
    have hsmall : 6 / R ^ 2 < eps := by
      have hR0 : 0 < R := by linarith
      rw [div_lt_iff₀ (by positivity : 0 < R ^ 2), mul_comm]
      exact (div_lt_iff₀ he).mp (by nlinarith [show R = 1 + 6 / eps from rfl])
    have hp := h R hR
    have ht := hp.add ((tendsto_const_nhds (x := (6 / R ^ 2))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add hp))
    rw [add_zero, mul_one, zero_add] at ht
    filter_upwards [hN, ht.eventually (gt_mem_nhds hsmall)] with n hn hlt
    obtain ⟨hl, hu⟩ := pair_tail_le_local_mass _ _ (hr n) _ R (hL n) hR
    have hc := le_trans (mul_nonneg (by positivity) (local_nonneg _ _ (hr n) _ _)) hl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hc hn.le)]
    apply lt_of_le_of_lt (div_le_div_of_nonneg_right hu hn.le)
    rw [add_div, mul_div_assoc, add_div, div_self hn.ne']
    exact hlt

end SpectralSITAnalysis
