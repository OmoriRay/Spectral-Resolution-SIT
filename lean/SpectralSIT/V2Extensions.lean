import SpectralSIT.VariationalPrinciple

/-! Algebraic and variational consequences of the estimates in Sections 6-10. -/
namespace SpectralSIT
open Lean.Grind Std

variable {K : Type} [Field K]

section DualPhase

instance : Sub (Complex K) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩

/-- The two Fourier sidebands have opposite cross terms in the two scans. -/
theorem dual_phase_parallelogram (x y : Complex K) :
    (x + y).normSq + (x - y).normSq = 2 * (x.normSq + y.normSq) := by
  change ((x.re + y.re)^2 + (x.im + y.im)^2) +
    ((x.re - y.re)^2 + (x.im - y.im)^2) =
    2 * ((x.re^2 + x.im^2) + (y.re^2 + y.im^2))
  grind

theorem dual_phase_lag_identity (c₁ s₁ c₂ s₂ : K) :
    (c₁*c₂ + s₁*s₂)^2 + (c₁*s₂ - s₁*c₂)^2 =
      (c₁^2 + s₁^2) * (c₂^2 + s₂^2) := by
  grind

/-- For a unit starting phase, the sum of the two lag products depends only
on the cosine u of the shift. The terms involving its sine v cancel. -/
theorem dual_phase_lag_sum (c s u v : K) (unit : c^2 + s^2 = 1) :
    c * (c*u - s*v) + s * (s*u + c*v) = u := by
  calc
    _ = (c^2 + s^2) * u := by grind
    _ = u := by rw [unit, Semiring.one_mul]

end DualPhase

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

section Support

/-- At each positive diameter bound, one gap constant works for all
admissible profiles within that bound. D and normSq refer to fixed data. -/
def BoundedSupportGap {P : Type} (admissible : P → Prop) (energy diameter : P → K)
    (D normSq : K) : Prop :=
  ∀ A : K, 0 < A → ∃ κ : K, 0 < κ ∧
    ∀ p, admissible p → diameter p ≤ A → D + κ * normSq ≤ energy p

variable {P : Type} {admissible : P → Prop} {energy diameter : P → K} {D normSq : K}

/-- A field-valued diameter is finite, including the case of zero diameter. -/
theorem no_bounded_minimizer (gap : BoundedSupportGap admissible energy diameter D normSq)
    (pos : 0 < normSq) {p : P} (hp : admissible p) : D < energy p := by
  obtain ⟨A, hA, hd⟩ := beyond (realLengths K) 0 (diameter p)
  obtain ⟨κ, hk, lower⟩ := gap A hA
  apply Std.lt_of_lt_of_le _ (lower p hp (Std.le_of_lt hd))
  have := OrderedRing.mul_pos hk pos
  grind

/-- The threshold N may depend on A. Every later diameter exceeds A. -/
theorem minimizing_diameter_unbounded
    (gap : BoundedSupportGap admissible energy diameter D normSq) (pos : 0 < normSq)
    (seq : Nat → P) (feasible : ∀ n, admissible (seq n))
    (minimizing : ∀ ε : K, 0 < ε → ∃ N, ∀ n ≥ N, energy (seq n) - D < ε) :
    ∀ A : K, 0 < A → ∃ N, ∀ n ≥ N, A < diameter (seq n) := by
  intro A hA
  obtain ⟨κ, hk, lower⟩ := gap A hA
  obtain ⟨N, hN⟩ := minimizing (κ * normSq) (OrderedRing.mul_pos hk pos)
  refine ⟨N, fun n hn => Std.not_le.mp fun hd => ?_⟩
  have := lower _ (feasible n) hd
  have := hN n hn
  grind

theorem strictly_positive_outside_zeros
    (gap : BoundedSupportGap admissible energy diameter D normSq)
    (pos : 0 < normSq) (zero : D = 0) {p : P} (hp : admissible p) : 0 < energy p := by
  rw [← zero]
  exact no_bounded_minimizer gap pos hp

end Support

/-- The energy excess and the spectral remainder each lie between zero
and the total error. The two input inequalities may both be equalities. -/
theorem spectral_error_decomposition {D spectral energy : K}
    (lower : D ≤ spectral) (upper : spectral ≤ energy) :
    energy - D = (energy - spectral) + (spectral - D) ∧
    0 ≤ energy - spectral ∧ energy - spectral ≤ energy - D ∧
    0 ≤ spectral - D ∧ spectral - D ≤ energy - D := by
  grind

section Gram

/-- The seminorm laws used below. The operator ring may be noncommutative. -/
structure OperatorSeminorm (R K : Type) [Ring R] [Field K] [LE K] where
  norm : R → K
  nonneg : ∀ X, 0 ≤ norm X
  one : norm 1 = 1
  neg : ∀ X, norm (-X) = norm X
  triangle : ∀ X Y, norm (X + Y) ≤ norm X + norm Y
  submul : ∀ X Y, norm (X * Y) ≤ norm X * norm Y

variable {R : Type} [Ring R] (S : OperatorSeminorm R K) {G H : R}

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
/-- A left inverse H suffices for the factorization H - 1 = H * (1 - G). -/
theorem gram_inv_error (inv : H * G = 1) :
    S.norm (H - 1) ≤ S.norm H * S.norm (G - 1) := by
  have factor : H * (1 - G) = H - 1 := by
    rw [Ring.sub_eq_add_neg, Semiring.left_distrib, Semiring.mul_one, Ring.mul_neg,
      inv, Ring.sub_eq_add_neg]
  have bound := S.submul H (1 - G)
  rwa [factor, ← AddCommGroup.neg_sub G 1, S.neg] at bound

theorem gram_inv_norm_le_two (inv : H * G = 1) (small : S.norm (G - 1) ≤ 1 / 2) :
    S.norm H ≤ 2 := by
  have triangle := S.triangle (H - 1) 1
  rw [AddCommGroup.sub_add_cancel, S.one] at triangle
  have half : (1 : K) / 2 * 2 = 1 := Field.div_mul_cancel (by grind)
  have twice : S.norm (G - 1) * 2 ≤ 1 := by grind
  have bound := OrderedRing.mul_le_mul_of_nonneg_left twice (S.nonneg H)
  have error := gram_inv_error S inv
  grind

theorem gram_inv_sub_id_le (inv : H * G = 1) (small : S.norm (G - 1) ≤ 1 / 2) :
    S.norm (H - 1) ≤ 2 * S.norm (G - 1) :=
  Std.le_trans (gram_inv_error S inv)
    (OrderedRing.mul_le_mul_of_nonneg_right (gram_inv_norm_le_two S inv small) (S.nonneg _))

end Gram
end SpectralSIT
