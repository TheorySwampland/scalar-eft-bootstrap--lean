import ScalarHull.Atom

/-! # A probability measure on the three-mass face -/

noncomputable section

open MeasureTheory ResearchAtlas.Atlas0102ScalarEftMomentConvexHull

namespace ScalarHull

private theorem atom_of_spectrum {t y : ℝ} {x : ℕ → ℝ} (hx : Spectrum t x)
    (hy : 1 ≤ y) (ht : y⁻¹ = t) :
    ∃ p : Measure SpectralPoint, p Set.univ = ENNReal.ofReal (x 0) ∧
      (∀ n, Integrable (wave n) p) ∧ (∀ d n, mixed p d n = t^d * x n) := by
  subst t
  obtain ⟨w, hw, hs⟩ := hx
  obtain ⟨p, hi, hm, _, hp⟩ := atom_exists hy w x hw hs
  exact ⟨p, hp, hi, hm⟩

/-- Combine the spectra at mass squared $1,2,3$ with a common normalization. -/
theorem three_atoms (x y z : ℕ → ℝ)
    (hx : Spectrum 1 x) (hy : Spectrum (1/2) y) (hz : Spectrum (1/3) z)
    (hn : x 0 + y 0 + z 0 = 1) :
    ∃ p : Measure SpectralPoint, p Set.univ = 1 ∧ (∀ n, Integrable (wave n) p) ∧
      ∀ d n, mixed p d n = 1^d * x n + (1/2 : ℝ)^d * y n + (1/3 : ℝ)^d * z n := by
  obtain ⟨p, hp, ip, mp⟩ := atom_of_spectrum (y := 1) hx le_rfl (by norm_num)
  obtain ⟨q, hq, iq, mq⟩ := atom_of_spectrum (y := 2) hy (by norm_num) (by norm_num)
  obtain ⟨r, hr, ir, mr⟩ := atom_of_spectrum (y := 3) hz (by norm_num) (by norm_num)
  refine ⟨p + q + r, ?_, fun n => ((ip n).add_measure (iq n)).add_measure (ir n), ?_⟩
  · rw [add_apply, add_apply, hp, hq, hr,
      ← ENNReal.ofReal_add hx.zero_nonneg hy.zero_nonneg,
      ← ENNReal.ofReal_add (add_nonneg hx.zero_nonneg hy.zero_nonneg) hz.zero_nonneg,
      hn, ENNReal.ofReal_one]
  · intro d n
    have hp' := integrable_mix_of_wave (ip n) d
    have hq' := integrable_mix_of_wave (iq n) d
    have hr' := integrable_mix_of_wave (ir n) d
    rw [mixed, integral_add_measure (hp'.add_measure hq') hr', integral_add_measure hp' hq']
    change mixed p d n + mixed q d n + mixed r d n = _
    rw [mp, mq, mr]

end ScalarHull
