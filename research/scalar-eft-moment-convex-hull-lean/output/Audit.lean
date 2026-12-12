import Solution

/-! The challenge and the independent positive-weight supplement are not imported. -/
open ScalarHull
open ResearchAtlas.Atlas0102ScalarEftMomentConvexHull
open ResearchAtlas.Atlas0102ScalarEftMomentConvexHull.Refutation

#check @not_scalar_moment_hull_exhaustion
#print not_scalar_moment_hull_exhaustion
#print axioms not_scalar_moment_hull_exhaustion
#print MomentHullConjecture
#print SpectralPoint
#print Coefficients
#print crossingCoefficient
#print angularKernel
#print moment
#print Feasible
#print coefficientBody
#print thresholdSet
#print optimalWeight
#print limitingMaximizers
#print scaleMass
#print completedHull
#print generators
#print ScalarHull.Spectrum
#print ScalarHull.LegPositive
#print ScalarHull.UniformExpectation
#print ScalarHull.mixed
#print ScalarHull.wave
#print ScalarHull.disp

#check @counterexample_of_pos
#check @exhaustion_fails_of_pos
#check @three_mass_family
#check @hull_sign
#check @grid_recur
#check @test_nonneg_of_interpolation
#check @compact_grid
#check @compact_penalty
#check @grid_far_test
#check @marker_raised
#check @feasible_scaleMass
#check @feasible_three
#check @three_atoms
#check @atom_exists
#check @wave_one_sq_eq
#check @wave_one_sq_bound
#check @uniform_wave_one_pow
#check @uniform_wave_pow
#check @SymSeries.exists_coefficients_total
#check @seriesCoeff_pair
#check @matrix_spectra
#check @geoTerm_hasSum
#check @evenCoeff_hasSum
#check @TauCeti.legP_mul_legP
#check @TauCeti.shiftedLegendre_eval₂_succ_succ

#print axioms TauCeti.legP_mul_legP
#print axioms TauCeti.shiftedLegendre_eval₂_succ_succ
#print axioms leg_recurrence
#print axioms LegPositive.mul
#print axioms LegPositive.even_hasSum
#print axioms angularPoly_coeff
#print axioms evenCoeff_self_pos
#print axioms evenCoeff_nonneg
#print axioms evenCoeff_hasSum
#print axioms geoTerm_hasSum
#print axioms heavy_nonneg
#print axioms matrix_spectra
#print axioms atom_exists
#print axioms three_atoms
#print axioms integral_moment_eq_disp
#print axioms feasible_of_disp
#print axioms feasible_three
#print axioms coeffGrid_symm
#print axioms coeffGrid_four
#print axioms wave_one_sq_eq
#print axioms wave_one_sq_bound
#print axioms wave_one_bound
#print axioms uniform_wave_one_pow
#print axioms uniform_wave_pow
#print axioms wave_sq_bound
#print axioms SymSeries.exists_coefficients_total
#print axioms seriesCoeff_pair
#print axioms sym_pair
#print axioms rational_rows
#print axioms rowTest_rational
#print axioms feasible_scaleMass
#print axioms compact_grid
#print axioms compact_penalty
#print axioms grid_far_test
#print axioms marker_raised
#print axioms grid_recur
#print axioms test_eq_rowTest
#print axioms light_two_eq_zero
#print axioms test_nonneg_of_interpolation
#print axioms hull_sign
#print axioms three_mass_family
#print axioms raw_violation
#print axioms counterexample_of_pos
#print axioms exhaustion_fails_of_pos
