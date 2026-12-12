import ScalarHull.StringDef

/-!
# Multiplication by the quadratic crossing invariant

The polynomial correction to the pair of propagators is independent of `s`.
This permits coefficient extraction before taking any infinite sum over levels.
See equations (4), (9), and (10) of the positive-weight witness.
-/

noncomputable section
open PowerSeries
namespace ScalarHull

/-- Evaluation of the quadratic invariant at the pole `s = y`. -/
def quadResidue (y : ℝ) : PowerSeries ℝ := 2 * (C y ^ 2 + C y * X + X ^ 2)

theorem quad_subst (y : ℝ) :
    quad = C (quadResidue y) - 2 * (cst y - sVar) * (cst y - tVar) := by
  simp only [quad, quadResidue, tVar, sVar, uVar, cst, map_mul, map_ofNat, map_add, map_pow]
  ring

theorem quad_mul_pole {y : ℝ} (hy : 0 < y) (F : PowerSeries ℝ) :
    quad * (C F * (gs y + gt y)) =
      C (quadResidue y * F) * (gs y + gt y) - C (2 * (2 * C y + X) * F) := by
  have h : (cst y - sVar) * (cst y - tVar) * (gs y + gt y) = C (2 * C y + X) := by
    rw [show C (2 * C y + X) = (cst y - sVar) + (cst y - tVar) by
      simp only [tVar, cst, uVar, map_add, map_mul, map_ofNat]
      ring]
    linear_combination (cst y - tVar) * gs_spec hy + (cst y - sVar) * gt_spec hy
  rw [quad_subst y, map_mul C (quadResidue y) F, map_mul C _ F, map_mul C 2 _,
    map_ofNat, ← h]
  ring

theorem seriesCoeff_quad_pole {y : ℝ} (hy : 0 < y) (F : PowerSeries ℝ)
    (r n : ℕ) (hr : 2 ≤ r) :
    seriesCoeff (quad * (C F * (gs y + gt y))) r n =
      pole y⁻¹ (fun a => (y⁻¹)^3 * coeff a (quadResidue y * F)) r n := by
  have hr' : r ≠ 0 := by omega
  rw [quad_mul_pole hy, seriesCoeff, map_sub, coeff_C_of_ne_zero hr', sub_zero]
  exact seriesCoeff_pole y _ r n hr

namespace VS

theorem coe_H_eq_quadResidue_mul (ℓ : ℝ) (j : ℕ) :
    (H ℓ j : PowerSeries ℝ) = quadResidue (mass ℓ j) * (R ℓ j : PowerSeries ℝ) := by
  have htwo : ((2 : Polynomial ℝ) : PowerSeries ℝ) = 2 := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_ofNat]
  simp only [H, quadResidue, Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_pow,
    Polynomial.coe_C, Polynomial.coe_X, htwo]

/-- All dispersive coefficients of the finite interpolant after multiplication
by `quad`. The subtraction is made level by level. -/
theorem seriesCoeff_quad_finiteSeries {ℓ : ℝ} (hl : 0 < ℓ) (K r n : ℕ) (hr : 2 ≤ r) :
    seriesCoeff (quad * finiteSeries ℓ K) r n =
      ∑ j ∈ Finset.range (K+1), pole (mass ℓ j)⁻¹
        (fun a => ((mass ℓ j)⁻¹)^3 * coeff a ((H ℓ j : PowerSeries ℝ) * E ℓ K j)) r n := by
  rw [finiteSeries, Finset.mul_sum, seriesCoeff, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [coe_H_eq_quadResidue_mul, mul_assoc (quadResidue (mass ℓ j))]
  exact seriesCoeff_quad_pole (mass_pos hl j) _ r n hr

end VS
end ScalarHull
