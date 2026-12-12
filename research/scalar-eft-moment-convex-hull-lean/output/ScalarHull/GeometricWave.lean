import ScalarHull.GeometricSum
import ScalarHull.Legendre

/-! # The three-mass spectra

Combining the geometric series and the Legendre identities proves nonnegativity,
absolute summability and the simultaneous Taylor identities for each of the
three mass shells. In the last row the diagonal coefficient is chosen once for
the entire spectrum.
-/

noncomputable section
namespace ScalarHull

/-- Convert any nonnegative even angular series using the Ferrers–Adams weights. -/
theorem AngularSum.spectrum {t : ℝ} {a x : ℕ → ℝ} (h : AngularSum t a x)
    (ht : 0 ≤ t) (hp : ∀ k, 0 ≤ a k) :
    ∃ s : ℝ, 0 ≤ s ∧ Spectrum t (fun n => x n - (if n = 0 then s else 0)) :=
  h.spectrum_of_weights ht hp evenCoeff evenCoeff_nonneg evenCoeff_hasSum

/-- Scalar removal for the symmetric double-residue matrix with entries
`C₁₃=e`, `C₂₂=1`, `C₂₃=-1`, `C₃₃=D` and all other upper-triangular entries zero. -/
theorem matrix_spectra {e : ℝ} (he : 0 < e) :
    ∃ D a b c : ℝ, 0 ≤ a ∧
      Spectrum 1 (fun n => e * residue 1 3 n - (if n = 0 then a else 0)) ∧
      Spectrum (1/2) (fun n => residue 2 2 n - residue 2 3 n - (if n = 0 then b else 0)) ∧
      Spectrum (1/3) (fun n => e * residue 3 1 n - residue 3 2 n + D * residue 3 3 n -
        (if n = 0 then c else 0)) := by
  obtain ⟨D, _, hD⟩ := heavy_nonneg he
  have h₂ : (0 : ℝ) < 2 := by norm_num
  have h₃ : (0 : ℝ) < 3 := by norm_num
  obtain ⟨a, ha, h₁⟩ := ((geoTerm_sum one_pos h₃).mul e).spectrum
    (by positivity) (fun k => (light_pos he k).le)
  obtain ⟨b, _, h₂'⟩ := ((geoTerm_sum h₂ h₂).sub (geoTerm_sum h₂ h₃)).spectrum
    (by positivity) middle_nonneg
  obtain ⟨c, _, h₃'⟩ := ((((geoTerm_sum h₃ one_pos).mul e).sub (geoTerm_sum h₃ h₂)).add
    ((geoTerm_sum h₃ h₃).mul D)).spectrum (by positivity) hD
  exact ⟨D, a, b, c, ha, by simpa only [inv_one] using h₁,
    by simpa only [one_div] using h₂', by simpa only [one_div] using h₃'⟩

end ScalarHull
