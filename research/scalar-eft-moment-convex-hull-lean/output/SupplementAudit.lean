import Supplement

open ScalarHull
open ScalarHull.VS

#check @optimalWeight_gt_half
#check @VS.raw_threshold_two_refined
#check @feasible_mix
#check @scaled_joint_mem
#check @completedHull_strict
#check @counterexample
#check @exhaustion_fails
#check @optimalWeight_pos
#check @optimalWeight_lower
#check @optimalWeight_gt_quarter
#check @optimalWeight_gt_two_fifths
#check @VS.spectrum_rows
#check @VS.rows_total
#check @VS.raw_normalized
#check @raw_threshold
#check @raw_threshold_two
#check @optimalWeight_near
#check @marked_of_rows
#check @marked_atom_series
#check @VS.exists_subtracted
#check @VS.finiteSeries_limit
#check @VS.sym_finiteSeries
#check @VS.H_even_hasSum
#check @VS.H_tsum_lt
#check @Gram.angularRoot_legPositive
#check @triangle_limit

#print axioms Polynomial.eval_nonneg_of_coeff_nonneg
#print axioms Gram.gram_terminal
#print axioms Gram.gram_step
#print axioms Gram.connect_comparison
#print axioms Gram.angularRoot_legPositive
#print axioms VS.H_even_hasSum
#print axioms VS.H_scalar
#print axioms VS.H_first_row
#print axioms VS.H_spin_two
#print axioms VS.coeff_H_bound
#print axioms VS.coeff_E_bound
#print axioms VS.coeff_E_tendsto
#print axioms VS.corr_bound
#print axioms VS.summable_R
#print axioms VS.tendsto_R_zero
#print axioms VS.H_one_tsum_le
#print axioms VS.H_tsum_lt
#print axioms VS.pairWeight_comm
#print axioms VS.R_mul_E_eq_pair_sum
#print axioms VS.finiteSeries_eq_pair_sum
#print axioms VS.sym_finiteSeries
#print axioms VS.seriesCoeff_quad_finiteSeries
#print axioms triangle_limit
#print axioms exists_coefficients_of_tendsto
#print axioms VS.finiteSeries_limit
#print axioms VS.exists_subtracted
#print axioms atom_series
#print axioms marked_atom_series
#print axioms hasSum_pole_of_mixed
#print axioms marked_of_rows
#print axioms VS.spectrum_rows
#print axioms VS.scalar_zero
#print axioms VS.rows_zero
#print axioms VS.rows_first
#print axioms VS.scalar_summable
#print axioms VS.rows_total
#print axioms VS.raw_normalized
#print axioms VS.raw_threshold
#print axioms VS.raw_threshold_two
#print axioms optimalWeight_near
#print axioms optimalWeight_lower
#print axioms optimalWeight_gt_quarter
#print axioms optimalWeight_gt_two_fifths
#print axioms optimalWeight_pos
#print axioms counterexample
#print axioms exhaustion_fails
#print axioms LegPositive.scalar_four
#print axioms VS.scalar_second
#print axioms VS.raw_threshold_two_refined
#print axioms optimalWeight_gt_half
#print axioms feasible_mix
#print axioms body_convex
#print axioms scaled_joint_mem
#print axioms completedHull_subset
#print axioms completedHull_strict
