import ScalarHull.StringDef
import TauCeti.Algebra.Polynomial.Eval.Sign
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! # All-order coefficient control at a level of the threshold witness

Each residue polynomial has nonnegative Taylor coefficients. Its value at
one half therefore bounds each coefficient, uniformly in the spacing of
the tower and with the explicit mass factor needed for summation.
-/

noncomputable section
open Polynomial Finset
namespace ScalarHull.VS

private theorem coeff_mul_nonneg {p q : ℝ[X]} (hp : ∀ i, 0 ≤ p.coeff i)
    (hq : ∀ i, 0 ≤ q.coeff i) (n : ℕ) : 0 ≤ (p*q).coeff n := by
  rw [coeff_mul]
  exact sum_nonneg fun i _ => mul_nonneg (hp i.1) (hq i.2)

private theorem numerator_nonneg {ℓ : ℝ} (hl : 0 < ℓ) (j n : ℕ) :
    0 ≤ (∏ i ∈ range j, (C ((1+ℓ)/2+i) + C ℓ * X)).coeff n := by
  induction j generalizing n with
  | zero =>
    rw [prod_range_zero, coeff_one]
    split <;> norm_num
  | succ j ih =>
    rw [prod_range_succ]
    refine coeff_mul_nonneg ih (fun d => ?_) n
    rw [coeff_add, coeff_C, coeff_C_mul_X]
    split_ifs <;> positivity

/-- Positivity before multiplication by the quadratic invariant. -/
theorem coeff_R_nonneg {ℓ : ℝ} (hl : 0 < ℓ) (j n : ℕ) : 0 ≤ (R ℓ j).coeff n := by
  have h (i : ℕ) : 0 ≤ (C (denom ℓ j)⁻¹).coeff i := by
    rw [coeff_C]
    split
    · exact (inv_pos.mpr (denom_pos hl j)).le
    · exact le_rfl
  have hprod := coeff_mul_nonneg (numerator_nonneg hl j) h
  rw [R, sq]
  exact coeff_mul_nonneg hprod hprod n

theorem eval_R_nonneg {ℓ : ℝ} (hl : 0 < ℓ) (j : ℕ) : 0 ≤ (R ℓ j).eval (1/2) :=
  Polynomial.eval_nonneg_of_coeff_nonneg (coeff_R_nonneg hl j) (by norm_num)

/-- Positivity after multiplication by the quadratic invariant. -/
theorem coeff_H_nonneg {ℓ : ℝ} (hl : 0 < ℓ) (j n : ℕ) : 0 ≤ (H ℓ j).coeff n := by
  have hm := mass_pos hl j
  rw [H]
  refine coeff_mul_nonneg (fun i => ?_) (coeff_R_nonneg hl j) n
  rw [coeff_ofNat_mul, coeff_add, coeff_add, ← C_pow, coeff_C, coeff_C_mul_X, coeff_X_pow]
  split_ifs <;> positivity

/-- The summand at any degree is dominated by the whole value at `1/2`. -/
theorem coeff_le_two_pow_eval {p : ℝ[X]} (hp : ∀ i, 0 ≤ p.coeff i) (n : ℕ) :
    p.coeff n ≤ 2^n * p.eval (1/2) := by
  have h : p.coeff n * (1/2)^n ≤ p.eval (1/2) := by
    rw [eval_eq_sum_range' (p := p) (n := p.natDegree+n+1) (by omega)]
    exact single_le_sum (f := fun i => p.coeff i * (1/2)^i)
      (fun i _ => mul_nonneg (hp i) (by positivity)) (mem_range.mpr (by omega))
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)] at h
  rw [mul_comm]
  exact h

/-- Level-independent bound before multiplication by the angular quadratic. -/
theorem coeff_R_bound {ℓ : ℝ} (hl : 0 < ℓ) (j n : ℕ) :
    |(R ℓ j).coeff n| ≤ 2^n * (R ℓ j).eval (1/2) := by
  rw [abs_of_nonneg (coeff_R_nonneg hl j n)]
  exact coeff_le_two_pow_eval (coeff_R_nonneg hl j) n

/-- All levels and all Taylor orders, for any strictly positive inverse spacing. -/
theorem coeff_H_bound {ℓ : ℝ} (hl : 0 < ℓ) (j n : ℕ) :
    |(H ℓ j).coeff n| ≤ 4 * 2^n * (mass ℓ j)^2 * (R ℓ j).eval (1/2) := by
  have hm := mass_ge_one hl j
  have hq : 2 * (mass ℓ j ^ 2 + mass ℓ j * (1/2) + (1/2 : ℝ)^2) ≤
      4 * mass ℓ j ^ 2 := by nlinarith [sq_nonneg (mass ℓ j - 1)]
  rw [abs_of_nonneg (coeff_H_nonneg hl j n)]
  calc
    _ ≤ 2^n * (H ℓ j).eval (1/2) := coeff_le_two_pow_eval (coeff_H_nonneg hl j) n
    _ ≤ 2^n * (4 * mass ℓ j ^ 2 * (R ℓ j).eval (1/2)) := by
      rw [eval_H]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hq (eval_R_nonneg hl j)) (by positivity)
    _ = _ := by ring

end ScalarHull.VS
