import ScalarHull.PropagatorSym
import ScalarHull.Invariant
import ScalarHull.Face

/-!
# A signed double-residue matrix with three squared masses

The off-diagonal entries (1,3) and (2,3) are e and -1. The diagonal
entries (2,2) and (3,3) are 1 and D. The factors of one half undo the
double counting in the six ordered terms of each diagonal pair.

The algebra holds for arbitrary scalar subtractions a,b,c. Choosing them
to remove spin zero, checking positivity, and normalizing the spectrum
are separate steps.
-/

noncomputable section

open PowerSeries ResearchAtlas.Atlas0102ScalarEftMomentConvexHull

namespace ScalarHull

/-- Addition of angular rows commutes with the full dispersive kernel. -/
theorem pole_add (z : ℝ) (h g : ℕ → ℝ) (r n : ℕ) :
    pole z (fun k => h k + g k) r n = pole z h r n + pole z g r n := by
  simp only [pole, mul_add, Finset.sum_add_distrib]
  ring

/-- Subtraction of angular rows commutes with the full dispersive kernel. -/
theorem pole_sub (z : ℝ) (h g : ℕ → ℝ) (r n : ℕ) :
    pole z (fun k => h k - g k) r n = pole z h r n - pole z g r n := by
  simp only [pole, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Overall scalar multiplication on a row, including its constant term. -/
theorem pole_mul (z c : ℝ) (h : ℕ → ℝ) (r n : ℕ) :
    pole z (fun k => c * h k) r n = c * pole z h r n := by
  simp only [pole, mul_add, Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · ring
  · apply Finset.sum_congr rfl
    intro k _
    ring

private lemma pole_scalar (z c : ℝ) (r n : ℕ) :
    pole z (fun k => if k = 0 then c else 0) r n =
      c * pole z (fun k => if k = 0 then 1 else 0) r n := by
  rw [← pole_mul]
  simp only [mul_ite, mul_one, mul_zero]

/-- The normalized, scalar-subtracted formal crossing expression. -/
def rationalSeries (e D a b c N : ℝ) : Series :=
  cst N⁻¹ *
    (((cst e * pair 1 3 + cst (1/2) * pair 2 2) +
      (-(pair 2 3) + cst (D/2) * pair 3 3)) +
      -(cst a * single 1 + cst b * single 2 + cst c * single 3))

theorem sym_rationalSeries (e D a b c N : ℝ) :
    SymSeries (rationalSeries e D a b c N) := by
  have h1 : (0:ℝ) < 1 := by norm_num
  have h2 : (0:ℝ) < 2 := by norm_num
  have h3 : (0:ℝ) < 3 := by norm_num
  exact .mul (.const _)
    (.add (.add (.add (.mul (.const _) (sym_pair h1 h3)) (.mul (.const _) (sym_pair h2 h2)))
        (.add (.neg (sym_pair h2 h3)) (.mul (.const _) (sym_pair h3 h3))))
      (.neg (.add (.add (.mul (.const _) (sym_single h1)) (.mul (.const _) (sym_single h2)))
        (.mul (.const _) (sym_single h3)))))

private lemma scAdd (f g : Series) (r n : ℕ) :
    seriesCoeff (f+g) r n = seriesCoeff f r n + seriesCoeff g r n := by
  simp only [seriesCoeff, map_add]

private lemma scNeg (f : Series) (r n : ℕ) :
    seriesCoeff (-f) r n = -seriesCoeff f r n := by
  simp only [seriesCoeff, map_neg]

private lemma scMul (c : ℝ) (f : Series) (r n : ℕ) :
    seriesCoeff (cst c * f) r n = c * seriesCoeff f r n := by
  simp only [seriesCoeff, cst, coeff_C_mul]

/-- One coefficient vector realizes all orders of the three dispersive rows. -/
theorem rational_rows (e D a b c N : ℝ) :
    ∃ g : Coefficients, ∀ r n, 2 ≤ r →
      coeffGrid g r n =
        pole 1 (fun k => N⁻¹ * (e * residue 1 3 k - (if k = 0 then a else 0))) r n +
        pole (1/2) (fun k => (N⁻¹ * (1/2:ℝ)^3) *
          (residue 2 2 k - residue 2 3 k - (if k = 0 then b else 0))) r n +
        pole (1/3) (fun k => (N⁻¹ * (1/3:ℝ)^3) *
          (e * residue 3 1 k - residue 3 2 k + D * residue 3 3 k -
            (if k = 0 then c else 0))) r n := by
  obtain ⟨g, hg⟩ := (sym_rationalSeries e D a b c N).exists_coefficients
  refine ⟨g, fun r n hr => ?_⟩
  have h1 : (0:ℝ) < 1 := by norm_num
  have h2 : (0:ℝ) < 2 := by norm_num
  have h3 : (0:ℝ) < 3 := by norm_num
  rw [hg r n hr]
  simp only [rationalSeries, scAdd, scNeg, scMul, seriesCoeff_pair h1 h3 r n hr,
    seriesCoeff_pair h2 h2 r n hr, seriesCoeff_pair h2 h3 r n hr, seriesCoeff_pair h3 h3 r n hr,
    seriesCoeff_single h1 r n hr, seriesCoeff_single h2 r n hr, seriesCoeff_single h3 r n hr]
  simp only [pole_mul, pole_sub, pole_add, one_div, inv_one]
  rw [pole_scalar 1 (1^3), pole_scalar (2:ℝ)⁻¹ ((2:ℝ)⁻¹^3),
    pole_scalar (3:ℝ)⁻¹ ((3:ℝ)⁻¹^3), pole_scalar 1 a, pole_scalar (2:ℝ)⁻¹ b,
    pole_scalar (3:ℝ)⁻¹ c]
  ring

/-- The middle row has a negative sign test independently of its removed scalar.
Only the mixed (2,3) pole contributes to the final number. -/
theorem rowTest_rational (b N : ℝ) :
    rowTest (fun k => (N⁻¹ * (1/2:ℝ)^3) *
      (residue 2 2 k - residue 2 3 k - (if k = 0 then b else 0))) =
      -28 / 2187 * N⁻¹ := by
  norm_num [rowTest, residue]
  ring

end ScalarHull
