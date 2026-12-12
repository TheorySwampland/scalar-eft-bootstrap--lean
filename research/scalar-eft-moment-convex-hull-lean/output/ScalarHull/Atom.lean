import ScalarHull.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# A positive spectrum at one mass

The same weights occur at every order. The absolute Bochner integrability
of each wave follows from its nonnegative, convergent spin sum.
-/
noncomputable section

open MeasureTheory ResearchAtlas.Atlas0102ScalarEftMomentConvexHull
open scoped ENNReal

namespace ScalarHull

/-- A single sequence of nonnegative even-spin weights at inverse mass squared $t$. -/
def Spectrum (t : ℝ) (x : ℕ → ℝ) : Prop :=
  ∃ w : ℕ → ℝ, (∀ j, 0 ≤ w j) ∧ ∀ n,
    HasSum (fun j => w j * (t ^ n * legendreCoefficient (2*(j+1)) n)) (x n)

theorem Spectrum.zero_nonneg {t : ℝ} {x : ℕ → ℝ} (hx : Spectrum t x) : 0 ≤ x 0 := by
  obtain ⟨w, hw, hs⟩ := hx
  rw [← (hs 0).tsum_eq]
  exact tsum_nonneg fun j =>
    mul_nonneg (hw j) (mul_nonneg (by simp) (legendreCoefficient_nonneg _ _))

/-- Construct a finite measure on the full spectral space, with all mixed moments
realized by this measure and all its mass on the prescribed mass shell. -/
theorem atom_exists {y : ℝ} (hy : 1 ≤ y) (w h : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hs : ∀ n, HasSum (fun j => w j * ((y⁻¹)^n * legendreCoefficient (2*(j+1)) n)) (h n)) :
    ∃ p : Measure SpectralPoint, (∀ n, Integrable (wave n) p) ∧
      (∀ d n, mixed p d n = (y⁻¹)^d * h n) ∧
      p {x | (x.2 : ℝ) ≠ y} = 0 ∧ p Set.univ = ENNReal.ofReal (h 0) := by
  let a : ℕ → SpectralPoint := fun j => (j, ⟨y, hy⟩)
  let c : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (w j)
  have hc : ∀ j, c j ≠ ∞ := fun _ => ENNReal.ofReal_ne_top
  have hreal : ∀ j, (c j).toReal = w j := fun j => ENNReal.toReal_ofReal (hw j)
  have hsum : ∀ n, HasSum (fun j => w j * wave n (a j)) (h n) := hs
  have hi : ∀ n, Integrable (wave n) (Measure.sum fun j => c j • Measure.dirac (a j)) := by
    intro n
    apply integrable_sum_dirac hc
    have hnorm : ∀ j, ‖wave n (a j)‖ = wave n (a j) :=
      fun j => Real.norm_of_nonneg (wave_nonneg n (a j))
    simp only [hreal, hnorm]
    exact (hsum n).summable
  refine ⟨_, hi, ?_, ?_, ?_⟩
  · intro d n
    rw [mixed, integral_sum_measure (integrable_mix_of_wave (hi n) d)]
    simp only [integral_smul_measure, integral_dirac, hreal, smul_eq_mul]
    refine ((HasSum.mul_left ((y⁻¹)^d) (hsum n)).congr_fun ?_).tsum_eq
    intro j
    exact mul_left_comm _ _ _
  · rw [Measure.sum_apply_eq_zero]
    intro j
    simp [Set.indicator, a]
  · have hzero : HasSum w (h 0) := by simpa only [wave_zero, mul_one] using hsum 0
    rw [Measure.sum_apply_of_countable, ← hzero.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg hw hzero.summable]
    simp [c]

end ScalarHull
