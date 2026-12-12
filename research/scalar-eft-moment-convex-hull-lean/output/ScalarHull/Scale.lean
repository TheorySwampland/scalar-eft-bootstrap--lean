import ScalarHull.Basic
import ScalarHull.Crossing

/-! # Scaling on the full space of probability measures

The map changes the mass coordinate only, so it pushes one common measure
through every equation in (F3). The remainder restriction is recorded separately.
-/
noncomputable section

open MeasureTheory ResearchAtlas.Atlas0102ScalarEftMomentConvexHull

namespace ScalarHull

/-! ## The order of the thresholds before closure -/

theorem threshold_mono {μ ν : ℝ} (h : μ ≤ ν) : thresholdSet ν ⊆ thresholdSet μ := by
  rintro z ⟨p,hp,hf⟩
  exact ⟨p, measure_mono_null (fun _ hx => lt_of_lt_of_le hx h) hp, hf⟩

theorem bounded_weight (μ : ℝ) :
    BddAbove ((fun z : Coefficients × Weight => (z.2 : ℝ)) '' thresholdSet μ) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨z,_,rfl⟩
  exact z.2.property.2

theorem weight_le_optimal {μ : ℝ} {z : Coefficients × Weight} (hz : z ∈ thresholdSet μ) :
    (z.2 : ℝ) ≤ optimalWeight μ :=
  le_csSup (bounded_weight μ) ⟨z,hz,rfl⟩

theorem optimal_mono_of_pos {μ ν : ℝ} (h : μ ≤ ν) (hν : 0 < optimalWeight ν) :
    optimalWeight ν ≤ optimalWeight μ := by
  unfold optimalWeight at *
  refine csSup_le_csSup (bounded_weight μ) ?_ (Set.image_mono (threshold_mono h))
  by_contra hn
  rw [Set.not_nonempty_iff_eq_empty.mp hn, Real.sSup_empty] at hν
  exact lt_irrefl _ hν

/-! ## A common pushforward for all orders -/

variable {t : ℝ}

/-- Push a point up by a mass-squared factor at least one. -/
def raisePoint (ht : 1 ≤ t) (x : SpectralPoint) : SpectralPoint :=
  (x.1, ⟨t * (x.2 : ℝ), one_le_mul_of_one_le_of_one_le ht x.2.property⟩)

theorem measurable_raisePoint (ht : 1 ≤ t) : Measurable (raisePoint ht) :=
  measurable_fst.prodMk
    (measurable_const.mul (measurable_subtypeVal.comp measurable_snd)).subtype_mk

theorem measurable_moment (k q : ℕ) : Measurable (moment k q) := by
  have hj : Measurable (fun i : ℕ => angularKernel (2 * (i+1)) k q) :=
    measurable_of_countable _
  exact ((measurable_subtypeVal.comp measurable_snd).pow_const (2 - (k : ℤ))).mul
    (hj.comp measurable_fst)

theorem moment_raisePoint (ht : 1 ≤ t) (k q : ℕ) (x : SpectralPoint) :
    moment k q (raisePoint ht x) = t ^ (2 - (k : ℤ)) * moment k q x := by
  simp only [moment, raisePoint, mul_zpow, mul_assoc]

theorem feasible_scaleMass {g : Coefficients} {p : Measure SpectralPoint}
    (h : Feasible g p) (ht : 1 ≤ t) :
    Feasible (scaleMass t g) (p.map (raisePoint ht)) := by
  have hm := measurable_raisePoint ht
  refine ⟨?_, ?_, ?_⟩
  · norm_num [scaleMass, h.1]
  · rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, h.2.1]
  intro k q hk hq
  obtain ⟨hi, he⟩ := h.2.2 k q hk hq
  have hcoef := coeffGrid_scaleMass t g (k-q) q
  simp only [coeffGrid, Nat.sub_add_cancel (show q ≤ k by omega)] at hcoef
  constructor
  · rw [integrable_map_measure (measurable_moment k q).aestronglyMeasurable hm.aemeasurable]
    simp only [Function.comp_def, moment_raisePoint]
    exact hi.const_mul _
  · rw [hcoef, he, integral_map hm.aemeasurable
      (measurable_moment k q).aestronglyMeasurable]
    simp only [moment_raisePoint, integral_const_mul]

theorem continuous_scaleMass (t : ℝ) : Continuous (scaleMass t) :=
  continuous_pi fun i => continuous_const.mul (continuous_apply i)

theorem raised_measure (ht : 1 ≤ t) (b : Weight) (r : Measure SpectralPoint) :
    (ENNReal.ofReal (b : ℝ) • Measure.dirac thresholdPoint + r).map (raisePoint ht) =
      ENNReal.ofReal (b : ℝ) • Measure.dirac (raisePoint ht thresholdPoint) +
      r.map (raisePoint ht) := by
  have hm := measurable_raisePoint ht
  rw [Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
    Measure.map_dirac' hm]

theorem invMass_raised_le {μ : ℝ} (ht : 1 ≤ t) (hμ : 1 < μ)
    {r : Measure SpectralPoint} (hr : r {x | (x.2 : ℝ) < μ} = 0)
    (hf : 3/2 < t ∨ 3/2 < μ) :
    ∀ᵐ x ∂r.map (raisePoint ht), invMass x ≤ 2/3 := by
  apply (ae_map_iff (measurable_raisePoint ht).aemeasurable
    (measurableSet_le measurable_invMass measurable_const)).mpr
  have ha : ∀ᵐ x ∂r, μ ≤ (x.2 : ℝ) := by
    rw [ae_iff]
    simpa only [not_le] using hr
  filter_upwards [ha] with x hx
  have hz : 3/2 ≤ t * (x.2 : ℝ) := by
    rcases hf with h | h
    · exact h.le.trans (le_mul_of_one_le_right (by linarith) x.2.property)
    · exact (h.le.trans hx).trans (le_mul_of_one_le_left (by linarith) ht)
  change (t * (x.2 : ℝ))⁻¹ ≤ 2/3
  rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < t * (x.2 : ℝ))]
  linarith

/-- Non-spin-two waves are supported away from the light shell for large
threshold or large scaling. This is stable under coefficient projection. -/
def Far (m : Grid) : Prop :=
  ∀ d n, 3 ≤ n → m (d+1) n ≤ (2/3 : ℝ) * m d n

theorem raised_far {μ : ℝ} (ht : 1 ≤ t) (hμ : 1 < μ)
    {r : Measure SpectralPoint} (hr : r {x | (x.2 : ℝ) < μ} = 0)
    (b : Weight) (hf : 3/2 < t ∨ 3/2 < μ)
    (hi : ∀ n, Integrable (wave n)
      ((ENNReal.ofReal (b : ℝ) • Measure.dirac thresholdPoint + r).map (raisePoint ht))) :
    Far (mixed ((ENNReal.ofReal (b : ℝ) • Measure.dirac thresholdPoint + r).map
      (raisePoint ht))) := by
  intro d n hn
  unfold mixed
  rw [← integral_const_mul]
  apply integral_mono_ae (integrable_mix_of_wave (hi n) (d+1))
    ((integrable_mix_of_wave (hi n) d).const_mul (2/3))
  change ∀ᵐ x ∂((ENNReal.ofReal (b : ℝ) • Measure.dirac thresholdPoint + r).map
      (raisePoint ht)), invMass x ^ (d+1) * wave n x ≤ 2 / 3 * (invMass x ^ d * wave n x)
  rw [raised_measure, ae_add_measure_iff]
  constructor
  · apply Measure.ae_smul_measure
    rw [ae_dirac_eq, Filter.eventually_pure]
    have hv : wave n (raisePoint ht thresholdPoint) = 0 := by
      have hv' : ¬ n ≤ spin (raisePoint ht thresholdPoint) := by
        change ¬ n ≤ 2
        omega
      simp [wave, legendreCoefficient, hv']
    simp [hv]
  · filter_upwards [invMass_raised_le ht hμ hr hf] with x hx
    rw [pow_succ, mul_comm _ (invMass x), mul_assoc]
    exact mul_le_mul_of_nonneg_right hx
      (mul_nonneg (pow_nonneg (invMass_pos x).le _) (wave_nonneg n x))

end ScalarHull
