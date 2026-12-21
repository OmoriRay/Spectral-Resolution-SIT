import SpectralSIT

-- Basic
#print axioms SpectralSIT.Complex.conj_conj
#print axioms SpectralSIT.Complex.conj_add
#print axioms SpectralSIT.Complex.conj_mul
#print axioms SpectralSIT.total_add
#print axioms SpectralSIT.total_scale
#print axioms SpectralSIT.total_swap
#print axioms SpectralSIT.total_perm
#print axioms SpectralSIT.Complex.normSq_nonneg
#print axioms SpectralSIT.total_mono
#print axioms SpectralSIT.total_nonneg
#print axioms SpectralSIT.total_subset

-- ConjugationGram
#print axioms SpectralSIT.J_involution
#print axioms SpectralSIT.J_antilinear
#print axioms SpectralSIT.fixed_iff
#print axioms SpectralSIT.reflection_perm
#print axioms SpectralSIT.conj_total
#print axioms SpectralSIT.gram_commutes
#print axioms SpectralSIT.inverse_commutes
#print axioms SpectralSIT.fixed_mutual_inverses
#print axioms SpectralSIT.inverse_fixed_bijective
#print axioms SpectralSIT.feasible_iff
#print axioms SpectralSIT.base_shift

-- BasisInvariance
#print axioms SpectralSIT.dot_comm
#print axioms SpectralSIT.dot_adjoint
#print axioms SpectralSIT.delta_sum
#print axioms SpectralSIT.transpose_left_inverse
#print axioms SpectralSIT.orthogonal_norm
#print axioms SpectralSIT.basis_invariance
#print axioms SpectralSIT.coordinate_counterexample

-- VariationalPrinciple
#print axioms SpectralSIT.beyond
#print axioms SpectralSIT.remove_error
#print axioms SpectralSIT.finite_support
#print axioms SpectralSIT.symmetric_cover
#print axioms SpectralSIT.finite_to_infinite
#print axioms SpectralSIT.sums_converge
#print axioms SpectralSIT.block_bounds
#print axioms SpectralSIT.spectral_lower_bound
#print axioms SpectralSIT.RegularEnergyModel.uniform_squeeze
#print axioms SpectralSIT.RegularEnergyModel.variational_principle
#print axioms SpectralSIT.gram_variational
#print axioms SpectralSIT.half_unique
#print axioms SpectralSIT.recover_integer
#print axioms SpectralSIT.multiplicity_unique
#print axioms SpectralSIT.signed_pair
#print axioms SpectralSIT.wave_bound
#print axioms SpectralSIT.varying_width

-- V2Extensions
#print axioms SpectralSIT.dual_phase_parallelogram
#print axioms SpectralSIT.dual_phase_lag_identity
#print axioms SpectralSIT.dual_phase_lag_sum
#print axioms SpectralSIT.no_bounded_minimizer
#print axioms SpectralSIT.minimizing_diameter_unbounded
#print axioms SpectralSIT.strictly_positive_outside_zeros
#print axioms SpectralSIT.spectral_error_decomposition
#print axioms SpectralSIT.gram_inv_error
#print axioms SpectralSIT.gram_inv_norm_le_two
#print axioms SpectralSIT.gram_inv_sub_id_le
