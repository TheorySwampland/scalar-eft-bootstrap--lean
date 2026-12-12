import ScalarHull.StringWeightDef
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.IntervalCases

/-!
# The gap-two normalization

At ℓ = 1, the forward residue is two at every level. Computing the first
three levels exactly and telescoping the remaining majorant bounds the total
dispersive mass, before the scalar partial waves are removed.

For a further refinement, at mass squared two the explicit scalar weight
is 3/40. One can also bound the nonscalar part from the first three moments.
For even spin j ≥ 2 and L = j(j+1), the combination
(3/14) v₁ − (1/21) v₂ + (1/140) v₃ − 1 equals
(L−6)(L−20)(L−42)/5040 ≥ 0. This observation is separate from the proved
estimate below, which uses the full forward mass.
-/

noncomputable section
open Finset

namespace ScalarHull.VS

theorem H_one_zero (j : ℕ) : (H 1 j).coeff 0 = 2 := by
  have hd : mass 1 j * (∏ i ∈ range j, ((1+(1:ℝ))/2+i+1*0)) = denom 1 j := by
    unfold mass denom
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [prod_range_succ, prod_range_succ, ← ih]
      push_cast
      ring
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_H, eval_R, mul_zero, add_zero,
    zero_pow (by decide : 2 ≠ 0), add_zero, mul_assoc, ← mul_pow, ← mul_assoc, hd,
    mul_inv_cancel₀ (denom_pos (by norm_num : (0:ℝ) < 1) j).ne', one_pow, mul_one]

private theorem weight_one_eq (j : ℕ) :
    (mass 1 j)⁻¹ ^ 3 * (H 1 j).coeff 0 = 2 / ((j:ℝ)+1)^3 := by
  rw [H_one_zero, mass, div_one, add_comm (1:ℝ), inv_pow, mul_comm, div_eq_mul_inv]

private def tailBound (j : ℕ) : ℝ := 1 / (((j:ℝ)+3) * (j+4))

private theorem tail_step (j : ℕ) :
    2 / (((3+j:ℕ) : ℝ)+1)^3 ≤ tailBound j - tailBound (j+1) := by
  unfold tailBound
  push_cast
  rw [show 3+(j:ℝ)+1 = j+4 by ring, show (j:ℝ)+1+3 = j+4 by ring,
    show (j:ℝ)+1+4 = j+5 by ring]
  field_simp
  linarith

private theorem weight_one_sum_le (N : ℕ) :
    (∑ j ∈ range N, (mass 1 j)⁻¹ ^ 3 * (H 1 j).coeff 0) ≤ 65/27 := by
  simp_rw [weight_one_eq]
  by_cases hN : N < 3
  · interval_cases N <;> norm_num [sum_range_succ]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hN)
  rw [sum_range_add]
  have h : (∑ j ∈ range n, 2 / (((3+j:ℕ) : ℝ)+1)^3) ≤ tailBound 0 := by
    refine (sum_le_sum (s := range n) (fun j _ => tail_step j)).trans ?_
    rw [sum_range_sub']
    exact sub_le_self _ (by unfold tailBound; positivity)
  norm_num [sum_range_succ, tailBound] at h ⊢
  linarith only [h]

theorem H_one_summable : Summable (fun j => (mass 1 j)⁻¹ ^ 3 * (H 1 j).coeff 0) :=
  summable_of_sum_range_le (fun j => by rw [weight_one_eq]; positivity) weight_one_sum_le

/-- In the usual notation the sum is `2 ζ(3)`. -/
theorem H_one_tsum_le : (∑' j, (mass 1 j)⁻¹ ^ 3 * (H 1 j).coeff 0) ≤ 65/27 :=
  H_one_summable.tsum_le_of_sum_range_le weight_one_sum_le

end ScalarHull.VS
