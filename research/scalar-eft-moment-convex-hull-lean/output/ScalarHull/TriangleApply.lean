import ScalarHull.Correction
import ScalarHull.InvariantLimit
import ScalarHull.Level
import ScalarHull.PropagatorSym
import ScalarHull.StringWeight
import ScalarHull.Triangle
import ScalarHull.TriangleApplyBound

/-!
# Passage from the finite crossing interpolant to the infinite moment system

The cutoff is inclusive. For every fixed pair of exponents, the upper half of
the row is controlled by the average correction and the lower half by the
summable series of evaluations at one half. We take the limit only after
extracting a row with s-exponent at least two, where the polynomial correction
from multiplication by the quadratic invariant vanishes.
-/

noncomputable section
open Filter Finset ResearchAtlas.Atlas0102ScalarEftMomentConvexHull
open scoped Topology

/-! ## Scalar subtraction at countably many masses

Only summability after the mass factor y⁻³ is required. Individual rows of a
scalar exchange are bounded by a fixed binomial factor times that weight.
The full exchange itself need not be summable in degrees zero and one.
-/

namespace ScalarHull

private theorem scalar_pole_mul (z c : ℝ) (h : ℕ → ℝ) (r n : ℕ) :
    pole z (fun k => c * h k) r n = c * pole z h r n := by
  unfold pole
  rw [mul_left_comm c, mul_add c, mul_sum]
  refine congrArg (z^(r-2) * ·) (congrArg (c * h n + ·) ?_)
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem scalar_pole_sub (z : ℝ) (h w : ℕ → ℝ) (r n : ℕ) :
    pole z (fun k => h k - w k) r n = pole z h r n - pole z w r n := by
  simp only [pole, mul_sub, sum_sub_distrib]
  ring

private theorem scalar_row_eq {y : ℝ} (hy : 0 < y) (a : ℝ) (r n : ℕ) (hr : 2 ≤ r) :
    seriesCoeff (cst a * single y) r n =
      pole y⁻¹ (fun k => (y⁻¹)^3 * (if k=0 then a else 0)) r n := by
  rw [show seriesCoeff (cst a * single y) r n = a * seriesCoeff (single y) r n by
    simp only [seriesCoeff, cst, PowerSeries.coeff_C_mul],
    seriesCoeff_single hy r n hr, ← scalar_pole_mul]
  congr 1
  funext k
  split <;> simp [mul_comm]

/-- Coefficients for a countable superposition of scalar exchanges.
The hypothesis is on the absolute dispersive mass, not the unsubtracted series. -/
theorem exists_scalar_coefficients {y : ℕ → ℝ} (hy : ∀ j, 1 ≤ y j) (a : ℕ → ℝ)
    (ha : Summable (fun j => ((y j)⁻¹)^3 * a j)) :
    ∃ g : Coefficients, ∀ r n, 2 ≤ r → HasSum (fun j => pole (y j)⁻¹
      (fun k => ((y j)⁻¹)^3 * (if k=0 then a j else 0)) r n) (coeffGrid g r n) := by
  let P (r n j : ℕ) :=
    pole (y j)⁻¹ (fun k => ((y j)⁻¹)^3 * (if k=0 then a j else 0)) r n
  let F (K : ℕ) := ∑ j ∈ range K, cst (a j) * single (y j)
  have hF (K : ℕ) : SymSeries (F K) :=
    SymSeries.sum fun j _ => (SymSeries.const _).mul (sym_single (zero_lt_one.trans_le (hy j)))
  have hs (r n : ℕ) : Summable (P r n) := by
    let b : ℝ := 1 + ∑ k ∈ range (n+1), ((r+n-k).choose (n-k) : ℝ) * 1
    apply (ha.norm.mul_left b).of_norm_bounded
    intro j
    simp only [Real.norm_eq_abs]
    refine abs_pole_le (z := (y j)⁻¹) (inv_nonneg.mpr (zero_le_one.trans (hy j)))
      (inv_le_one_of_one_le₀ (hy j)) (w := fun _ => 1)
      (h := fun k => ((y j)⁻¹)^3 * (if k=0 then a j else 0))
      (c := |((y j)⁻¹)^3 * a j|) ?_ r n
    intro k
    rw [one_mul]
    split
    · exact le_rfl
    · rw [mul_zero, abs_zero]; exact abs_nonneg _
  have ht (r n : ℕ) (hr : 2 ≤ r) :
      Tendsto (fun K => seriesCoeff (F K) r n) atTop (𝓝 (∑' j, P r n j)) := by
    apply (hs r n).hasSum.tendsto_sum_nat.congr'
    refine Eventually.of_forall fun K => ?_
    simp only [F, seriesCoeff, map_sum]
    exact sum_congr rfl fun j _ => (scalar_row_eq (zero_lt_one.trans_le (hy j)) (a j) r n hr).symm
  obtain ⟨g, hg⟩ := exists_coefficients_of_tendsto (F := F) (A := fun r n => ∑' j, P r n j)
    (Eventually.of_forall hF) ht
  refine ⟨g, fun r n hr => ?_⟩
  rw [hg r n hr]
  exact (hs r n).hasSum

/-- A summable scalar subtraction preserves all crossing equations with a
single adjusted coefficient vector. -/
theorem exists_subtracted_of_sum {y : ℕ → ℝ} {h : Grid} {g : Coefficients}
    (hy : ∀ j, 1 ≤ y j)
    (hg : ∀ r n, 2 ≤ r → HasSum (fun j => pole (y j)⁻¹
      (fun k => ((y j)⁻¹)^3 * h j k) r n) (coeffGrid g r n))
    (a : ℕ → ℝ) (ha : Summable (fun j => ((y j)⁻¹)^3 * a j)) :
    ∃ b : Coefficients, ∀ r n, 2 ≤ r → HasSum (fun j => pole (y j)⁻¹
      (fun k => ((y j)⁻¹)^3 * (h j k - (if k=0 then a j else 0))) r n) (coeffGrid b r n) := by
  obtain ⟨s, hs⟩ := exists_scalar_coefficients hy a ha
  refine ⟨g + (-1:ℝ) • s, fun r n hr => ?_⟩
  simp only [coeffGrid_add, coeffGrid_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    neg_one_mul, ← sub_eq_add_neg]
  refine ((hg r n hr).sub (hs r n hr)).congr_fun fun j => ?_
  rw [← scalar_pole_sub]
  simp only [mul_sub]

end ScalarHull

/-! ## Limit of the corrected crossing expressions -/

open PowerSeries

namespace ScalarHull.VS

/-- All orders use the same residue family H. The first conclusion supplies
absolute convergence over levels, and the second identifies the limit of
the coefficients of the finite rational expressions. -/
theorem finiteSeries_limit {ℓ : ℝ} (hl : 0 < ℓ) (r n : ℕ) (hr : 2 ≤ r) :
    Summable (fun j => pole (mass ℓ j)⁻¹
      (fun a => ((mass ℓ j)⁻¹)^3 * (H ℓ j).coeff a) r n) ∧
    Tendsto (fun K => seriesCoeff (quad * finiteSeries ℓ K) r n) atTop
      (𝓝 (∑' j, pole (mass ℓ j)⁻¹ (fun a => ((mass ℓ j)⁻¹)^3 * (H ℓ j).coeff a) r n)) := by
  let F (K j : ℕ) := pole (mass ℓ j)⁻¹ (fun a =>
    ((mass ℓ j)⁻¹)^3 * coeff a ((H ℓ j : PowerSeries ℝ) * E ℓ K j)) r n
  let G (j : ℕ) := pole (mass ℓ j)⁻¹ (fun a => ((mass ℓ j)⁻¹)^3 * (H ℓ j).coeff a) r n
  have hyA (j : ℕ) : (j : ℝ) ≤ ℓ * mass ℓ j := by
    rw [mass, mul_add, mul_one, mul_div_cancel₀ _ hl.ne']
    exact le_add_of_nonneg_left hl.le
  have hlim (j : ℕ) : Tendsto (fun K => F K j) atTop (𝓝 (G j)) :=
    corrected_row_tendsto (q := fun K => E ℓ K j) (coeff_E_tendsto hl j)
      (mass ℓ j) (H ℓ j) r n
  have hm (K j : ℕ) (hj : j ≤ K) :
      |F K j| ≤ (rowFactor r n + 1) * ((R ℓ j).eval (1/2) / mass ℓ j) * corr ℓ K j := by
    refine (corrected_row_bound (p := H ℓ j) (q := E ℓ K j)
      (mass_ge_one hl j) (R_half_nonneg ℓ j) (coeff_H_bound hl j)
      (fun a => coeff_E_bound hl K j a hj) r n).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (div_nonneg (R_half_nonneg ℓ j) (mass_pos hl j).le)) (corr_nonneg hl K j)
  obtain ⟨B, hB, heB, heS⟩ := corr_bound hl
  have htri := triangle_limit (r := fun j => (R ℓ j).eval (1/2)) (y := mass ℓ)
    (e := corr ℓ) (f := F) (g := G)
    (R_half_nonneg ℓ) (R_antitone hl) (tendsto_R_zero hl) (mass_ge_one hl) hl.le hyA
    (summable_R hl) (corr_nonneg hl) hB heB heS hlim
    (add_pos_of_nonneg_of_pos (rowFactor_nonneg r n) zero_lt_one) hm
  refine ⟨htri.1, htri.2.congr' (Eventually.of_forall fun K => ?_)⟩
  exact (seriesCoeff_quad_finiteSeries hl K r n hr).symm

/-- Crossing of the finite interpolants gives one coefficient vector for
the full unnormalized dispersive sums before scalar subtraction. -/
theorem finiteSeries_coefficients {ℓ : ℝ} (hl : 0 < ℓ)
    (hs : ∀ K, SymSeries (finiteSeries ℓ K)) :
    ∃ g : Coefficients, ∀ r n, 2 ≤ r → coeffGrid g r n =
      ∑' j, pole (mass ℓ j)⁻¹ (fun a => ((mass ℓ j)⁻¹)^3 * (H ℓ j).coeff a) r n :=
  exists_coefficients_of_tendsto (l := atTop) (F := fun K => quad * finiteSeries ℓ K)
    (A := fun r n => ∑' j, pole (mass ℓ j)⁻¹
      (fun a => ((mass ℓ j)⁻¹)^3 * (H ℓ j).coeff a) r n)
    (Eventually.of_forall fun K => SymSeries.two.mul (hs K))
    (fun r n hr => (finiteSeries_limit hl r n hr).2)

/-- Levelwise removal of a summable sequence of scalar weights. The same
coefficient vector represents every signed row of the adjusted spectrum. -/
theorem exists_subtracted {ℓ : ℝ} (hl : 0 < ℓ) (hs : ∀ K, SymSeries (finiteSeries ℓ K))
    (a : ℕ → ℝ) (ha : Summable (fun j => ((mass ℓ j)⁻¹)^3 * a j)) :
    ∃ g : Coefficients, ∀ r n, 2 ≤ r → HasSum (fun j => pole (mass ℓ j)⁻¹
      (fun k => ((mass ℓ j)⁻¹)^3 * ((H ℓ j).coeff k - (if k=0 then a j else 0))) r n)
      (coeffGrid g r n) := by
  obtain ⟨g, hg⟩ := finiteSeries_coefficients hl hs
  refine exists_subtracted_of_sum (h := fun j k => (H ℓ j).coeff k)
    (g := g) (mass_ge_one hl) (fun r n hr => ?_) a ha
  rw [hg r n hr]
  exact (finiteSeries_limit hl r n hr).1.hasSum

/-- Absolute convergence of each nonnegative angular moment before scalar removal. -/
theorem summable_H_coeff {ℓ : ℝ} (hl : 0 < ℓ) (a : ℕ) :
    Summable (fun j => ((mass ℓ j)⁻¹)^3 * (H ℓ j).coeff a) := by
  refine ((summable_R hl).mul_left (4 * 2^a : ℝ)).of_norm_bounded fun j => ?_
  have hy := mass_pos hl j
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < ((mass ℓ j)⁻¹)^3)]
  refine (mul_le_mul_of_nonneg_left (coeff_H_bound hl j a) (by positivity)).trans_eq ?_
  field_simp

/-- All angular moments remain summable after the scalar subtraction. -/
theorem summable_subtracted {ℓ : ℝ} (hl : 0 < ℓ) (s : ℕ → ℝ)
    (ha : Summable (fun j => ((mass ℓ j)⁻¹)^3 * s j)) (a : ℕ) :
    Summable (fun j => ((mass ℓ j)⁻¹)^3 * ((H ℓ j).coeff a - (if a=0 then s j else 0))) := by
  cases a with
  | zero => simpa [mul_sub] using (summable_H_coeff hl 0).sub ha
  | succ a => simpa using summable_H_coeff hl (a+1)

end ScalarHull.VS
