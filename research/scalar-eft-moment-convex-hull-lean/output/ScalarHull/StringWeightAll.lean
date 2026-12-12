import ScalarHull.StringWeightDef
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# A strict bound on the total forward weight for every positive spacing

Let `r j = (R ℓ j).eval 0`. At every level after the first, the entire
unsubtracted forward weight is strictly less than `r j - r (j+1)`.
Keeping the first difference exactly gives a quantitative finite-gap bound.
-/

noncomputable section
open Finset

namespace ScalarHull.VS

variable {ℓ : ℝ}

/-- The dispersive weight before removal of the scalar. -/
theorem H_forward_weight (hl : 0 < ℓ) (j : ℕ) :
    ((mass ℓ j)⁻¹)^3 * ((H ℓ j).coeff 0) = 2*ℓ * (R ℓ j).eval 0 / (ℓ+j) := by
  have hm : mass ℓ j = (ℓ+j)/ℓ := by rw [mass, add_div, div_self hl.ne']
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_H, mul_zero, add_zero,
    zero_pow (by decide : 2 ≠ 0), add_zero, hm]
  field_simp

private theorem R_forward_pos (hl : 0 < ℓ) (j : ℕ) : 0 < (R ℓ j).eval 0 := by
  rw [eval_R]
  have hp : 0 < ∏ i ∈ range j, ((1+ℓ)/2+i+ℓ*0) := by
    simp only [mul_zero, add_zero]
    exact prod_pos fun _ _ => by positivity
  have hd := denom_pos hl j
  positivity

/-- Bound the weight of level j+1 by a difference of consecutive residues. -/
theorem H_forward_step (hl : 0 < ℓ) (j : ℕ) :
    ((mass ℓ (j+1))⁻¹)^3 * ((H ℓ (j+1)).coeff 0) <
      (R ℓ j).eval 0 - (R ℓ (j+1)).eval 0 := by
  have hr : ((1+3*ℓ)/2+j)^2 * (R ℓ (j+1)).eval 0 =
      ((1+ℓ)/2+j)^2 * (R ℓ j).eval 0 := by
    rw [eval_R, eval_R]
    simp only [denom, prod_range_succ, mul_inv, mul_zero, add_zero]
    field_simp
  rw [H_forward_weight hl, Nat.cast_succ, div_lt_iff₀ (by positivity)]
  apply (mul_lt_mul_iff_right₀ (show 0 < ((1+ℓ)/2+j)^2 by positivity)).mp
  have hp : 0 < ℓ * ((j:ℝ)+1/2 + 2*((j:ℝ)+1)*ℓ + 3*ℓ^2/2) * (R ℓ (j+1)).eval 0 := by
    have hi := R_forward_pos hl (j+1)
    positivity
  linear_combination hp + (ℓ+(j+1)) * hr

private theorem H_forward_tail (hl : 0 < ℓ) (N : ℕ) :
    (∑ j ∈ range N, ((mass ℓ (j+3))⁻¹)^3 * ((H ℓ (j+3)).coeff 0)) ≤
      (R ℓ 2).eval 0 := by
  calc
    _ ≤ ∑ j ∈ range N, ((R ℓ (j+2)).eval 0 - (R ℓ ((j+1)+2)).eval 0) :=
      sum_le_sum fun j _ => by
        rw [show j+1+2 = j+2+1 by omega]
        exact (H_forward_step hl (j+2)).le
    _ ≤ _ := by
      rw [sum_range_sub' (fun j => (R ℓ (j+2)).eval 0)]
      exact sub_le_self _ (R_forward_pos hl _).le

theorem H_summable (hl : 0 < ℓ) :
    Summable (fun j => ((mass ℓ j)⁻¹)^3 * ((H ℓ j).coeff 0)) := by
  apply (summable_nat_add_iff 3).mp
  refine summable_of_sum_range_le ?_ (H_forward_tail hl)
  intro j
  rw [H_forward_weight hl]
  exact div_nonneg (mul_nonneg (by positivity) (R_forward_pos hl _).le) (by positivity)

/-- Uniform strict estimate for every positive real parameter. In combination
with the first scalar subtraction, the marked weight exceeds
`(1+3*ℓ)/(4+6*ℓ)`, which is strictly larger than a quarter. -/
theorem H_tsum_lt (hl : 0 < ℓ) :
    (∑' j, ((mass ℓ j)⁻¹)^3 * ((H ℓ j).coeff 0)) < 3 - 2*ℓ/(1+3*ℓ) := by
  have ht := ((summable_nat_add_iff 3).mpr (H_summable hl)).tsum_le_of_sum_range_le
    (H_forward_tail hl)
  have h01 : ((mass ℓ 0)⁻¹)^3 * ((H ℓ 0).coeff 0) +
      ((mass ℓ 1)⁻¹)^3 * ((H ℓ 1).coeff 0) + (R ℓ 1).eval 0 =
      3 - 2*ℓ/(1+3*ℓ) := by
    rw [H_forward_weight hl, H_forward_weight hl, R_zero, Polynomial.eval_one,
      eval_R, denom, prod_range_one, prod_range_one]
    norm_num
    field_simp
    ring
  rw [← (H_summable hl).sum_add_tsum_nat_add 3, sum_range_succ, sum_range_succ, sum_range_one]
  linarith only [ht, h01, H_forward_step hl 1]

end ScalarHull.VS
