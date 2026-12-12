import ScalarHull.Gram
import ScalarHull.Legendre
import ScalarHull.StringDef

/-!
# Nonnegative partial waves at all uniform mass levels

The Gram recurrence proves positivity of each unsquared numerator.
Ferrers–Adams linearization (via LegPositive.mul) preserves positivity and
parity when squaring and when multiplying by the quadratic invariant.
-/

noncomputable section
open ResearchAtlas.Atlas0102ScalarEftMomentConvexHull
namespace ScalarHull

theorem Gram.angularRoot_legPositive (n : ℕ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    LegPositive n (Gram.angularRoot n ℓ) := by
  refine ⟨Gram.angularCoeff n ℓ, Gram.angularCoeff_nonneg n hℓ,
    fun j h => Gram.angularCoeff_support n ℓ j (Or.inr h), ?_⟩
  exact fun x => Gram.angularRoot_expand n ℓ x (fun d => leg d x)
    (leg_zero x) (leg_one x) (fun d => leg_recurrence d x)

namespace VS

theorem R_eval_angular (ℓ : ℝ) (j : ℕ) (z : ℝ) (hℓ : 0 < ℓ) :
    (R ℓ j).eval (mass ℓ j * (z-1)/2) =
      ((denom ℓ j)⁻¹)^2 * (Gram.angularRoot j ℓ z * Gram.angularRoot j ℓ z) := by
  have hp : (∏ i ∈ Finset.range j, ((1+ℓ)/2+i+ℓ*(mass ℓ j * (z-1)/2))) =
      Gram.angularRoot j ℓ z := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mass]
    field_simp
    ring
  rw [eval_R, hp]
  ring

/-- Every unamplified residue has nonnegative even partial waves. -/
theorem R_legPositive {ℓ : ℝ} (hℓ : 0 < ℓ) (j : ℕ) :
    LegPositive (2*j) (fun z => (R ℓ j).eval (mass ℓ j * (z-1)/2)) := by
  have hp := Gram.angularRoot_legPositive j hℓ.le
  simp only [fun z => R_eval_angular ℓ j z hℓ, two_mul j]
  exact (hp.mul hp).smul (sq_nonneg _)

private theorem angular_quad (y z : ℝ) :
    2 * (y^2 + y * (y * (z-1)/2) + (y * (z-1)/2)^2) =
      y^2 * (5/3 * leg 0 z + 1/3 * leg 2 z) := by
  rw [leg_zero, leg_two]
  ring

/-- Every amplified residue has a single finite expansion in nonnegative
even partial waves with degree at most 2j+2. -/
theorem H_legPositive {ℓ : ℝ} (hℓ : 0 < ℓ) (j : ℕ) :
    LegPositive (2*j+2) (fun z => (H ℓ j).eval (mass ℓ j * (z-1)/2)) := by
  have hq : LegPositive 2 (fun z => mass ℓ j ^ 2 * (5/3 * leg 0 z + 1/3 * leg 2 z)) :=
    ((((legPositive_leg 0).mono (by decide : 0 ≤ 2) rfl).smul (by norm_num : (0:ℝ) ≤ 5/3)).add
      ((legPositive_leg 2).smul (by norm_num : (0:ℝ) ≤ 1/3))).smul (sq_nonneg _)
  simp only [eval_H, angular_quad]
  rw [Nat.add_comm (2*j) 2]
  exact hq.mul (R_legPositive hℓ j)

/-- The inverse affine substitution used in the all-order coefficient identity. -/
theorem H_legPositive_eval {ℓ : ℝ} (hℓ : 0 < ℓ) (j : ℕ) (u : ℝ) :
    (H ℓ j).eval u = (H ℓ j).eval (mass ℓ j * ((1 + 2 * ((mass ℓ j)⁻¹ * u))-1)/2) := by
  have hm := (mass_pos hℓ j).ne'
  congr 1
  field_simp
  ring

/-- At the first mass the scalar is 5/3 and the spin-two residue is 1/3. -/
theorem H_first (ℓ u : ℝ) :
    (H ℓ 0).eval u = (5/3) * leg 0 (1+2*u) + (1/3) * leg 2 (1+2*u) := by
  rw [eval_H, mass_zero, R_zero, Polynomial.eval_one, leg_zero, leg_two]
  ring

/-- One set of nonnegative weights at each level gives all its Taylor coefficients. -/
theorem H_even_hasSum {ℓ : ℝ} (hl : 0 < ℓ) (j n : ℕ) :
    HasSum (fun d => (H_legPositive hl j).weight (2*d) *
      (((mass ℓ j)⁻¹)^n * legendreCoefficient (2*d) n)) ((H ℓ j).coeff n) :=
  (H_legPositive hl j).even_hasSum (by omega) (H ℓ j) (mass ℓ j)⁻¹
    (H_legPositive_eval hl j) n

theorem H_spin_two {ℓ : ℝ} (hl : 0 < ℓ) :
    (H_legPositive hl 0).weight 2 = 1/3 := by
  have hf : LegPositive 2 (fun z => (H ℓ 0).eval (mass ℓ 0 * (z-1)/2)) := H_legPositive hl 0
  change hf.weight 2 = _
  rw [hf.spin_two]
  norm_num [eval_H]

theorem H_scalar {ℓ : ℝ} (hl : 0 < ℓ) :
    (H_legPositive hl 0).weight 0 = 5/3 := by
  have hf : LegPositive 2 (fun z => (H ℓ 0).eval (mass ℓ 0 * (z-1)/2)) := H_legPositive hl 0
  change hf.weight 0 = _
  rw [hf.scalar]
  norm_num [eval_H]

/-- All nonscalar Taylor coefficients of the first residue are supplied by spin two. -/
theorem H_first_row {ℓ : ℝ} (_hl : 0 < ℓ) (n : ℕ) :
    (H ℓ 0).coeff n - (if n = 0 then 5/3 else 0) = 1/3 * legendreCoefficient 2 n := by
  have h : H ℓ 0 = Polynomial.C (5/3) + Polynomial.C (1/3) * angularPoly 2 1 := by
    refine Polynomial.funext fun u => ?_
    rw [H_first, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_C, angularPoly_eval, leg_zero, mul_one, one_mul]
  rw [h, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul, angularPoly_coeff,
    one_pow, one_mul]
  ring

end VS
end ScalarHull
