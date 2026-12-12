import ScalarHull.Feasibility
import ScalarHull.GeometricWave
import ScalarHull.Rational
import ScalarHull.Hull

/-! # A family violating every uniform three-shell bound

The light-to-heavy positive entry can be made arbitrarily small relative to
the fixed negative middle-to-heavy entry. The compensating heavy diagonal and
the common normalization are allowed to depend on that choice.
-/

noncomputable section
open MeasureTheory ResearchAtlas.Atlas0102ScalarEftMomentConvexHull

namespace ScalarHull

private theorem normalization {x y z : ℕ → ℝ} (hx : Spectrum 1 x)
    (hy : Spectrum (1/2) y) (hz : Spectrum (1/3) z) (h1 : 0 < x 1) :
    ∃ N : ℝ, 0 < N ∧
      N⁻¹ * x 0 + (N⁻¹ * (1/2:ℝ)^3) * y 0 + (N⁻¹ * (1/3:ℝ)^3) * z 0 = 1 := by
  let N := x 0 + (1/2:ℝ)^3 * y 0 + (1/3:ℝ)^3 * z 0
  have hN : 0 < N :=
    add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (hx.zero_pos h1) (mul_nonneg (by norm_num) hy.zero_nonneg))
      (mul_nonneg (by norm_num) hz.zero_nonneg)
  refine ⟨N, hN, ?_⟩
  rw [mul_assoc N⁻¹ _ (y 0), mul_assoc N⁻¹ _ (z 0), ← mul_add, ← mul_add]
  exact inv_mul_cancel₀ hN.ne'

/-- Raw feasibility, an exact negative middle-row signal and a small light
marker, all with the same normalization. -/
theorem three_mass_family {e : ℝ} (he : 0 < e) :
    ∃ (N : ℝ) (g : Coefficients) (p : Measure SpectralPoint), 0 < N ∧ Feasible g p ∧
      defect (coeffGrid g) = 0 ∧ test (coeffGrid g) = -28 / 2187 * N⁻¹ ∧
      marker (coeffGrid g) ≤ 336 * e * N⁻¹ := by
  obtain ⟨D,a,b,c,ha,hx,hy,hz⟩ := matrix_spectra he
  obtain ⟨N,hN,hn⟩ := normalization hx hy hz (by
    norm_num [residue]
    linarith)
  obtain ⟨g,hg⟩ := rational_rows e D a b c N
  obtain ⟨p,hp⟩ := feasible_three (hx.mul (inv_pos.mpr hN).le)
    (hy.mul (k := N⁻¹ * (1/2:ℝ)^3) (by positivity))
    (hz.mul (k := N⁻¹ * (1/3:ℝ)^3) (by positivity)) hn hg
  obtain ⟨hd,hm⟩ := three_forward hg
  refine ⟨N,g,p,hN,hp,hd,?_,?_⟩
  · rw [test_eq_rowTest hg (fun r n _ _ => coeffGrid_symm g r n), rowTest_rational]
  · rw [hm]
    norm_num [residue]
    nlinarith [mul_nonneg ha (inv_pos.mpr hN).le]

/-- The forward face of the raw feasible set admits no uniform lower bound
of the type imposed by the whole completed hull. -/
theorem raw_violation {K : ℝ} (hK : 0 ≤ K) :
    ∃ (g : Coefficients) (p : Measure SpectralPoint), Feasible g p ∧
      defect (coeffGrid g) = 0 ∧ test (coeffGrid g) + K * marker (coeffGrid g) < 0 := by
  let e := (1:ℝ) / (100000 * (K+1))
  have he : 0 < e := by unfold e; positivity
  have heq : 100000 * (K+1) * e = 1 := by
    unfold e
    field_simp
  obtain ⟨N,g,p,hN,hp,hd,ht,hm⟩ := three_mass_family he
  refine ⟨g,p,hp,hd,?_⟩
  rw [ht]
  have h : -28 / 2187 + K * (336 * e) < 0 := by
    nlinarith only [he, heq]
  calc
    _ ≤ -28 / 2187 * N⁻¹ + K * (336 * e * N⁻¹) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hm hK)
    _ = (-28 / 2187 + K * (336 * e)) * N⁻¹ := by ring
    _ < 0 := mul_neg_of_neg_of_pos h (inv_pos.mpr hN)

/-- An explicit separation result, assuming just the threshold-2 positivity
contained in the conjecture. The independent witness removes that premise. -/
theorem counterexample_of_pos (hb : 0 < optimalWeight 2) :
    ∃ (g : Coefficients) (p : Measure SpectralPoint), Feasible g p ∧ g ∉ completedHull := by
  obtain ⟨K,hK,h⟩ := hull_sign hb
  obtain ⟨g,p,hp,hd,ht⟩ := raw_violation hK
  exact ⟨g,p,hp,fun hg => ht.not_ge (h g hg hd)⟩

theorem exhaustion_fails_of_pos (hb : 0 < optimalWeight 2) :
    coefficientBody ≠ completedHull := by
  obtain ⟨g,p,hp,hg⟩ := counterexample_of_pos hb
  intro he
  apply hg
  rw [← he]
  exact subset_closure (s := {a | ∃ q, Feasible a q}) ⟨p,hp⟩

end ScalarHull
