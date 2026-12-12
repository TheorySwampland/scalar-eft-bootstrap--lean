import ScalarHull.Tower
import ScalarHull.Scale
import ScalarHull.GramLegendre
import ScalarHull.StringPair
import ScalarHull.StringWeightAll
import ScalarHull.StringWeightOne
import ScalarHull.TriangleApply

/-! # Strict positive weight at every finite second threshold

The first level of the positive tower is isolated after scalar subtraction.
A telescoping inequality for the other levels gives a uniform quantitative bound.
-/
noncomputable section
open MeasureTheory ResearchAtlas.Atlas0102ScalarEftMomentConvexHull

namespace ScalarHull
namespace VS

variable {ℓ : ℝ}

/-- The unnormalized scalar coefficient at each level. -/
def scalar (hl : 0 < ℓ) (j : ℕ) : ℝ := (H_legPositive hl j).weight 0

def rows (hl : 0 < ℓ) (j n : ℕ) : ℝ :=
  ((mass ℓ j)⁻¹)^3 * ((H ℓ j).coeff n - (if n=0 then scalar hl j else 0))

theorem spectrum_rows (hl : 0 < ℓ) (j : ℕ) :
    Spectrum (mass ℓ j)⁻¹ (rows hl j) := by
  have h : Spectrum (mass ℓ j)⁻¹
      (fun n => (H ℓ j).coeff n - (if n=0 then scalar hl j else 0)) :=
    spectrum_of_even_hasSum (w := fun d => (H_legPositive hl j).weight (2*d))
      (fun d => (H_legPositive hl j).weight_nonneg (2*d)) (H_even_hasSum hl j)
  exact h.mul (pow_nonneg (inv_pos.mpr (mass_pos hl j)).le 3)

theorem scalar_zero (hl : 0 < ℓ) : scalar hl 0 = 5/3 := H_scalar hl

theorem rows_zero (hl : 0 < ℓ) (j : ℕ) :
    rows hl j 0 = ((mass ℓ j)⁻¹)^3 * (H ℓ j).coeff 0 - ((mass ℓ j)⁻¹)^3 * scalar hl j := by
  rw [rows, ite_eq_left rfl, mul_sub]

theorem rows_first (hl : 0 < ℓ) (n : ℕ) :
    rows hl 0 n = 1/3 * legendreCoefficient 2 n := by
  rw [rows, scalar_zero hl, mass_zero, inv_one, one_pow, one_mul, H_first_row hl]

theorem scalar_summable (hl : 0 < ℓ) :
    Summable (fun j => ((mass ℓ j)⁻¹)^3 * scalar hl j) := by
  refine Summable.of_nonneg_of_le
    (fun j => mul_nonneg (pow_nonneg (inv_pos.mpr (mass_pos hl j)).le _)
      ((H_legPositive hl j).weight_nonneg _)) ?_ (H_summable hl)
  intro j
  have hv := (spectrum_rows hl j).zero_nonneg
  rw [rows_zero] at hv
  exact sub_nonneg.mp hv

theorem rows_total (hl : 0 < ℓ) :
    1/3 ≤ ∑' j, rows hl j 0 ∧
    (∑' j, rows hl j 0) ≤ (∑' j, ((mass ℓ j)⁻¹)^3 * (H ℓ j).coeff 0) - 5/3 := by
  have ha := scalar_summable hl
  have hs : Summable (fun j => rows hl j 0) :=
    summable_subtracted hl (scalar hl) ha 0
  constructor
  · have h0 : rows hl 0 0 = 1 / 3 := by
      rw [rows_first hl]
      simp [legendreCoefficient_eq_choose]
    exact h0.symm.le.trans (hs.le_tsum 0 fun j _ => (spectrum_rows hl j).zero_nonneg)
  · have h0 : 5/3 ≤ ∑' j, ((mass ℓ j)⁻¹)^3 * scalar hl j := by
      have h := ha.le_tsum 0 (fun j _ =>
        mul_nonneg (pow_nonneg (inv_pos.mpr (mass_pos hl j)).le _)
          ((H_legPositive hl j).weight_nonneg _))
      simpa only [mass_zero, inv_one, one_pow, one_mul, scalar_zero hl] using h
    simp only [rows_zero]
    rw [(H_summable hl).tsum_sub ha]
    exact sub_le_sub le_rfl h0

/-- A single probability measure satisfying the whole infinite family of
angular equations, with its marked and unmarked parts at distinct thresholds. -/
theorem raw_normalized (hl : 0 < ℓ) :
    ∃ z ∈ thresholdSet (1 + 1/ℓ), (z.2 : ℝ) = (1/3) / (∑' j, rows hl j 0) := by
  have hμ : 1 < 1 + 1/ℓ := lt_add_of_pos_right _ (by positivity)
  have hy (j : ℕ) : 1 + 1/ℓ ≤ mass ℓ (j+1) := by
    unfold mass
    push_cast
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (le_add_of_nonneg_left (Nat.cast_nonneg j)) hl.le)
  have ha := scalar_summable hl
  obtain ⟨g,hg⟩ := exists_subtracted hl (sym_finiteSeries hl) (scalar hl) ha
  exact marked_of_rows (y := mass ℓ) (h := rows hl)
    hμ (by norm_num : (0:ℝ) < 1/3) (mass_zero ℓ) hy (rows_first hl) (spectrum_rows hl)
    (summable_subtracted hl (scalar hl) ha) hg

theorem raw_threshold (hl : 0 < ℓ) :
    ∃ z ∈ thresholdSet (1 + 1/ℓ), (1+3*ℓ)/(4+6*ℓ) < (z.2 : ℝ) := by
  obtain ⟨z,hz,he⟩ := raw_normalized hl
  refine ⟨z,hz,?_⟩
  rw [he]
  have hb := rows_total hl
  have hp := (show (0:ℝ) < 1/3 by norm_num).trans_le hb.1
  rw [div_lt_div_iff₀ (by positivity) hp]
  have h1 : 2*ℓ/(1+3*ℓ) < 3 - (∑' j, rows hl j 0) - 5/3 := by
    linarith only [hb.2, H_tsum_lt hl]
  rw [div_lt_iff₀ (by positivity)] at h1
  linarith

/-- One and the same raw pair works throughout the gap interval (1,2]. -/
theorem raw_threshold_two :
    ∃ z ∈ thresholdSet 2, 9/20 ≤ (z.2 : ℝ) := by
  have hl : (0:ℝ) < 1 := zero_lt_one
  obtain ⟨z,hz,he⟩ := raw_normalized hl
  rw [show (1:ℝ) + 1/1 = 2 by norm_num] at hz
  refine ⟨z,hz,?_⟩
  have hb := rows_total hl
  have hp := (show (0:ℝ) < 1/3 by norm_num).trans_le hb.1
  rw [he, le_div_iff₀ hp]
  linarith only [hb.2, H_one_tsum_le]

end VS

/-- An explicit strict lower bound at every real second threshold. -/
theorem optimalWeight_lower (μ : ℝ) (hμ : 1 < μ) :
    (μ+2) / (4*μ+2) < optimalWeight μ := by
  let ℓ := (μ-1)⁻¹
  have hl : 0 < ℓ := inv_pos.mpr (sub_pos.mpr hμ)
  have hm : 1 + 1/ℓ = μ := by
    unfold ℓ
    rw [one_div, inv_inv]
    ring
  obtain ⟨z,hz,hb⟩ := VS.raw_threshold hl
  rw [hm] at hz
  have he : (μ+2)/(4*μ+2) = (1+3*ℓ)/(4+6*ℓ) := by
    rw [div_eq_div_iff (by linarith) (by positivity)]
    unfold ℓ
    have hne : μ - 1 ≠ 0 := by linarith
    field_simp
    ring
  exact he.trans_lt (hb.trans_le (weight_le_optimal hz))

theorem optimalWeight_gt_quarter (μ : ℝ) (hμ : 1 < μ) :
    1/4 < optimalWeight μ := by
  refine lt_trans ?_ (optimalWeight_lower μ hμ)
  rw [lt_div_iff₀ (by linarith : 0 < 4*μ+2)]
  linarith

theorem optimalWeight_pos (μ : ℝ) (hμ : 1 < μ) :
    0 < optimalWeight μ :=
  lt_trans (by norm_num) (optimalWeight_gt_quarter μ hμ)

theorem optimalWeight_near (μ : ℝ) (hu : μ ≤ 2) :
    9/20 ≤ optimalWeight μ := by
  obtain ⟨z,hz,hb⟩ := VS.raw_threshold_two
  exact hb.trans (weight_le_optimal (threshold_mono hu hz))

theorem optimalWeight_gt_two_fifths (μ : ℝ) (hμ : 1 < μ) (hu : μ ≤ 2) :
    2/5 < optimalWeight μ := by
  refine lt_of_le_of_lt ?_ (optimalWeight_lower μ hμ)
  rw [le_div_iff₀ (by linarith : 0 < 4*μ+2)]
  linarith

end ScalarHull
