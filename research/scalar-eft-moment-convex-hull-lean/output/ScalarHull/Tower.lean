import ScalarHull.Feasibility
import ScalarHull.AtomSeries
import ScalarHull.GeometricSum

/-! # Normalizing an infinite tower with one isolated spin-two level

No cutoff or separate choice of measure for a derivative order occurs here.
-/

noncomputable section
open MeasureTheory ResearchAtlas.Atlas0102ScalarEftMomentConvexHull
namespace ScalarHull

private theorem pole_scale_row (z c : ℝ) (h : ℕ → ℝ) (r n : ℕ) :
    pole z (fun i => c * h i) r n = c * pole z h r n := by
  simp only [pole, mul_add, Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

/-- All-order raw marked feasibility from unnormalized spectral rows. -/
theorem marked_of_rows {μ a : ℝ} (hμ : 1 < μ) (ha : 0 < a)
    {y : ℕ → ℝ} {h : Grid} (hy₀ : y 0 = 1) (hy : ∀ j, μ ≤ y (j+1))
    (h₀ : ∀ n, h 0 n = a * legendreCoefficient 2 n)
    (hsp : ∀ j, Spectrum (y j)⁻¹ (h j))
    (hs : ∀ n, Summable fun j => h j n)
    {g : Coefficients} (hg : ∀ r n, 2 ≤ r →
      HasSum (fun j => pole (y j)⁻¹ (h j) r n) (coeffGrid g r n)) :
    ∃ z ∈ thresholdSet μ, (z.2 : ℝ) = a / (∑' j, h j 0) := by
  let N := ∑' j, h j 0
  have haN : a ≤ N := by
    have hzero : h 0 0 = a := by simp [h₀, legendreCoefficient_eq_choose]
    exact hzero.symm.le.trans ((hs 0).le_tsum 0 fun j _ => (hsp j).zero_nonneg)
  have hN := ha.trans_le haN
  have hn := (inv_pos.mpr hN).le
  let b : Weight := ⟨a/N, (div_pos ha hN).le, (div_le_one hN).mpr haN⟩
  let H : Grid := fun j n => N⁻¹ * h j n
  have hH : ∀ n, H 0 n = (b : ℝ) * legendreCoefficient 2 n := by
    intro n
    simp only [H, b, h₀, div_eq_mul_inv]
    ring
  obtain ⟨r, hr, hi, hm, hp⟩ :=
    marked_atom_series μ b y H hμ.le b.property.1 hy₀ hy hH
      (fun j => (hsp (j+1)).mul hn) (fun n => (hs n).mul_left N⁻¹)
  refine ⟨(N⁻¹ • g, b), ⟨r,hr,?_⟩, rfl⟩
  refine feasible_of_disp ?_ hi ?_
  · have he : (∑' j, H j 0) = 1 := by
      simp only [H, tsum_mul_left]
      exact inv_mul_cancel₀ hN.ne'
    rw [hp, he, ENNReal.ofReal_one]
  · intro i n hi'
    change coeffGrid (N⁻¹ • g) i n = _
    rw [coeffGrid_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
    apply HasSum.unique _ (hasSum_pole_of_mixed (y := y) (h := H) hm i n)
    exact ((hg i n hi').mul_left N⁻¹).congr_fun fun j =>
      pole_scale_row (y j)⁻¹ N⁻¹ (h j) i n

end ScalarHull
