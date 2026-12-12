import Solution
import ScalarHull.Positive
import ScalarHull.Inclusion

/-! # Individual clauses of Atlas 0102, independently of the reductio -/

noncomputable section
open ResearchAtlas.Atlas0102ScalarEftMomentConvexHull

namespace ScalarHull

/-- A single feasible point outside the full proposed closed convex hull. -/
theorem counterexample :
    ∃ (g : Coefficients) (p : MeasureTheory.Measure SpectralPoint),
      Feasible g p ∧ g ∉ completedHull :=
  counterexample_of_pos (optimalWeight_pos 2 (by norm_num))

/-- The exhaustion equality itself fails. -/
theorem exhaustion_fails : coefficientBody ≠ completedHull :=
  exhaustion_fails_of_pos (optimalWeight_pos 2 (by norm_num))

/-- The whole completed hull is a proper subset of the body. -/
theorem completedHull_strict : completedHull ⊂ coefficientBody :=
  ⟨completedHull_subset, fun h => exhaustion_fails (Set.Subset.antisymm h completedHull_subset)⟩

/-- Scalar extraction for an even quartic, by evaluation at three points. -/
theorem LegPositive.scalar_four {f : ℝ → ℝ} (hf : LegPositive 4 f) :
    hf.weight 0 = (57 * f 0 + 34 * f 1 - f 2) / 90 := by
  have h₁ : hf.weight 1 = 0 := hf.weight_parity (by decide)
  have h₃ : hf.weight 3 = 0 := hf.weight_parity (by decide)
  have leg3 (x : ℝ) : leg 3 x = (5*x^3-3*x)/2 := by
    have h := leg_recurrence 1 x
    norm_num [leg_one, leg_two] at h
    linarith
  have leg4 (x : ℝ) : leg 4 x = (35*x^4-30*x^2+3)/8 := by
    have h := leg_recurrence 2 x
    norm_num [leg_two, leg3] at h
    linarith
  have he (x : ℝ) : f x = hf.weight 0 + hf.weight 2 * ((3*x^2 - 1)/2) +
      hf.weight 4 * ((35*x^4-30*x^2+3)/8) := by
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h₁, h₃,
      zero_mul, add_zero, leg_zero, mul_one, leg_two, leg4] using hf.expand x
  rw [he 0, he 1, he 2]
  ring

namespace VS

/-- The scalar at squared mass two, before the dispersive mass factor. -/
theorem scalar_second (h : (0:ℝ) < 1) : scalar h 1 = 3/5 := by
  have hf : LegPositive 4 (fun z => (H 1 1).eval (mass 1 1 * (z-1)/2)) :=
    H_legPositive h 1
  change hf.weight 0 = _
  rw [hf.scalar_four]
  norm_num [eval_H, eval_R, denom, mass, Finset.prod_range_one]

/-- Keeping the first two scalar subtractions gives a raw weight above one half. -/
theorem raw_threshold_two_refined :
    ∃ z ∈ thresholdSet 2, 360/719 ≤ (z.2 : ℝ) := by
  have hl : (0:ℝ) < 1 := zero_lt_one
  obtain ⟨z,hz,he⟩ := raw_normalized hl
  rw [show (1:ℝ) + 1/1 = 2 by norm_num] at hz
  refine ⟨z,hz,?_⟩
  have ha := scalar_summable hl
  have hpart : 5/3 + 3/40 ≤ ∑' j, ((mass 1 j)⁻¹)^3 * scalar hl j := by
    refine le_trans ?_ (ha.sum_le_tsum (Finset.range 2) (fun j _ =>
      mul_nonneg (pow_nonneg (inv_pos.mpr (mass_pos hl j)).le _)
        ((H_legPositive hl j).weight_nonneg _)))
    have h0 : scalar hl 0 = 5/3 := H_scalar hl
    norm_num [Finset.sum_range_succ, h0, scalar_second hl, mass]
  have hp := (show (0:ℝ) < 1/3 by norm_num).trans_le (rows_total hl).1
  rw [he, le_div_iff₀ hp]
  simp only [rows, ite_eq_left (rfl : (0 : ℕ) = 0), mul_sub]
  rw [(H_summable hl).tsum_sub ha]
  linarith only [hpart, H_one_tsum_le]

end VS

theorem optimalWeight_gt_half (μ : ℝ) (hu : μ ≤ 2) :
    1/2 < optimalWeight μ := by
  obtain ⟨z,hz,hb⟩ := VS.raw_threshold_two_refined
  exact lt_of_lt_of_le (by norm_num : (1:ℝ)/2 < 360/719)
    (hb.trans (weight_le_optimal (threshold_mono hu hz)))

end ScalarHull
