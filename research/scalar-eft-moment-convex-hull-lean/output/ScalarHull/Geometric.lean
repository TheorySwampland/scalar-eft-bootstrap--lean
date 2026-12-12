import ScalarHull.Series
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Positive even-power series for the three residues

The binomial transform is obtained as the even part of the sum at two opposite
ratios. All identities are `HasSum` statements at arbitrary order, so they also
provide the summability needed to compose with the Legendre expansion.
-/

noncomputable section
namespace ScalarHull

/-- Coefficient of the angular monomial of degree `2*k` in the crossed pair
`1/(m-u) + 1/(m+y+u)`, with angular coordinate `1+2u/y`. -/
def geoTerm (y m : ℝ) (k : ℕ) : ℝ := (4 / y) * (y / (2*m+y))^(2*k+1)

theorem geoTerm_pos {y m : ℝ} (hy : 0 < y) (hm : 0 < m) (k : ℕ) :
    0 < geoTerm y m k := by
  unfold geoTerm
  positivity

/-- Binomial transform of a geometric series with a constant multiplier. -/
private theorem geo_binomial {r : ℝ} (hr : ‖r‖ < 1) (a d : ℝ) (n : ℕ) :
    HasSum (fun j : ℕ => a * r^j * (j.choose n : ℝ) * d^n)
      (a / (1-r) * (r*d / (1-r))^n) := by
  rw [← hasSum_nat_add_iff' n]
  have hz : (∑ j ∈ Finset.range n, a * r^j * (j.choose n : ℝ) * d^n) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj)]
  rw [hz, sub_zero]
  convert (hasSum_choose_mul_geometric_of_norm_lt_one n hr).mul_left (a * r^n * d^n) using 1
  · funext j
    rw [pow_add]
    ring
  · rw [div_pow, mul_pow, one_div, ← inv_pow, pow_succ]
    ring

/-- Exact Taylor moment of the nonnegative even angular series. -/
theorem geoTerm_hasSum {y m : ℝ} (hy : 0 < y) (hm : 0 < m) (n : ℕ) :
    HasSum (fun k => geoTerm y m k * (((2*k).choose n : ℝ) * 2^n) * (y⁻¹)^n)
      (residue y m n) := by
  let x := y / (2*m+y)
  let d := 2 / y
  let a := x*d
  have hx : 0 < x := by unfold x; positivity
  have hx' : x < 1 := (div_lt_one (by positivity : 0 < 2*m+y)).mpr (by linarith)
  have hn : ‖x‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hx]
  have hp : a / (1-x) = m⁻¹ := by
    rw [div_eq_iff (sub_pos.mpr hx').ne']
    dsimp only [a, d, x]
    field_simp
    ring
  have hm' : a / (1- -x) = (m+y)⁻¹ := by
    rw [div_eq_iff (show 1- -x ≠ 0 by linarith)]
    dsimp only [a, d, x]
    field_simp
    ring
  let f : ℕ → ℝ := fun j => a * x^j * (j.choose n : ℝ) * d^n +
    a * (-x)^j * (j.choose n : ℝ) * d^n
  have hs : HasSum f (residue y m n) := by
    have h := (geo_binomial hn a d n).add
      (geo_binomial (show ‖-x‖ < 1 by rwa [norm_neg]) a d n)
    convert h using 1
    unfold residue
    rw [neg_mul, neg_div, hp, hm', neg_pow]
    ring
  have he : f ∘ (2 * ·) =
      fun k => geoTerm y m k * (((2*k).choose n : ℝ) * 2^n) * (y⁻¹)^n := by
    funext k
    dsimp only [Function.comp_apply, f]
    rw [(even_two_mul k).neg_pow]
    dsimp only [geoTerm, a, d, x]
    rw [pow_succ, div_pow]
    ring
  rw [← he, (mul_right_injective₀ (two_ne_zero' ℕ)).hasSum_iff]
  · exact hs
  · intro j hj
    rw [range_two_mul, Set.mem_ofPred_eq] at hj
    dsimp only [f]
    rw [(Nat.not_even_iff_odd.mp hj).neg_pow]
    ring

/-- Light row of the signed double-residue matrix. -/
theorem light_pos {e : ℝ} (he : 0 < e) (k : ℕ) : 0 < e * geoTerm 1 3 k :=
  mul_pos he (geoTerm_pos one_pos (by norm_num) k)

/-- The self-interaction at mass squared two dominates its negative term. -/
theorem middle_nonneg (k : ℕ) : 0 ≤ geoTerm 2 2 k - geoTerm 2 3 k := by
  apply sub_nonneg.mpr
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 4 / 2)
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

/-- The lightest crossed mass dominates the negative term at large orders.
One nonnegative diagonal coefficient covers the remaining finite range. -/
theorem heavy_nonneg {e : ℝ} (he : 0 < e) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k, 0 ≤ e * geoTerm 3 1 k - geoTerm 3 2 k + D * geoTerm 3 3 k := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one he (by norm_num : (5/7 : ℝ) < 1)
  refine ⟨(9/7)^N, by positivity, fun k => ?_⟩
  have h₁ : 0 < geoTerm 3 1 k := geoTerm_pos (by norm_num) one_pos k
  have h₃ : 0 < geoTerm 3 3 k := geoTerm_pos (by norm_num) (by norm_num) k
  rcases le_total N (2*k+1) with hk | hk
  · have hb : (5/7 : ℝ)^(2*k+1) ≤ e :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans hN.le
    have heq : geoTerm 3 2 k = (5/7 : ℝ)^(2*k+1) * geoTerm 3 1 k := by
      unfold geoTerm
      rw [mul_left_comm ((5/7 : ℝ)^(2*k+1)), ← mul_pow]
      norm_num
    rw [heq]
    exact add_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_right hb h₁.le))
      (mul_nonneg (by positivity) h₃.le)
  · have hb : (9/7 : ℝ)^(2*k+1) ≤ (9/7)^N :=
      pow_le_pow_right₀ (by norm_num) hk
    have heq : geoTerm 3 2 k = (9/7 : ℝ)^(2*k+1) * geoTerm 3 3 k := by
      unfold geoTerm
      rw [mul_left_comm ((9/7 : ℝ)^(2*k+1)), ← mul_pow]
      norm_num
    rw [heq, sub_add_eq_add_sub, add_comm]
    exact sub_nonneg.mpr <| (mul_le_mul_of_nonneg_right hb h₃.le).trans
      (le_add_of_nonneg_right (mul_pos he h₁).le)

end ScalarHull
