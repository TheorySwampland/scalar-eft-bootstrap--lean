import ScalarHull.Core
import Mathlib.Algebra.Polynomial.Reverse

/-!
# Crossing in the two exponents

Reflection uses the homogeneous degree, also for the cubic whose specialization
at $s=1$ only has degree two. This proves the swap of the exponents directly
for the polynomial from (F1).
-/
noncomputable section

open Polynomial ResearchAtlas.Atlas0102ScalarEftMomentConvexHull

namespace ScalarHull

private theorem reflect_power {p : ℝ[X]} {d : ℕ}
    (hd : p.natDegree ≤ d) (hp : reflect d p = p) (i : ℕ) :
    (p ^ i).natDegree ≤ d * i ∧ reflect (d * i) (p ^ i) = p ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ, pow_succ]
    exact ⟨natDegree_mul_le_of_le ih.1 hd, by rw [reflect_mul _ _ ih.1 hd, ih.2, hp]⟩

private theorem invariant_reflect (i j : ℕ) :
    let p : ℝ[X] := (1 + X^2 + (1 + X)^2)^i * (-(X * (1 + X)))^j
    reflect (2*i + 3*j) p = p := by
  have hd : (1 + X : ℝ[X]).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (by simp) (by simp)
  have hr : reflect 1 (1 + X : ℝ[X]) = 1 + X := by
    rw [reflect_add, reflect_one, pow_one, reflect_one_X, add_comm]
  have hd₂ : (1 + X^2 + (1 + X)^2 : ℝ[X]).natDegree ≤ 2 :=
    natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (by simp) (by simp))
      (natDegree_pow_le_of_le 2 hd)
  have hr₂ : reflect 2 (1 + X^2 + (1 + X)^2 : ℝ[X]) = 1 + X^2 + (1 + X)^2 := by
    have hs : reflect 2 ((1 + X : ℝ[X])^2) = (1 + X)^2 := by
      rw [pow_two, reflect_mul _ _ hd hd, hr]
    rw [reflect_add, reflect_add, reflect_one, reflect_monomial, hs]
    norm_num [add_comm]
  have hdX : (X : ℝ[X]).natDegree ≤ 2 := by simp
  have hd₃ : (-(X * (1 + X)) : ℝ[X]).natDegree ≤ 3 :=
    natDegree_neg_le_of_le (natDegree_mul_le_of_le hdX hd)
  have hr₃ : reflect 3 (-(X * (1 + X)) : ℝ[X]) = -(X * (1 + X)) := by
    have hs : reflect 2 (X : ℝ[X]) = X := by
      simpa only [pow_one, show revAt 2 1 = 1 from rfl] using reflect_monomial 2 1 (R := ℝ)
    rw [reflect_neg, reflect_mul _ _ hdX hd, hs, hr]
  obtain ⟨ha, ha'⟩ := reflect_power hd₂ hr₂ i
  obtain ⟨hb, hb'⟩ := reflect_power hd₃ hr₃ j
  dsimp only
  rw [reflect_mul _ _ ha hb, ha', hb']

/-- Swapping $s$ and $u$ preserves every homogeneous invariant in (F1). -/
theorem coeffGrid_symm (g : Coefficients) (r n : ℕ) :
    coeffGrid g r n = coeffGrid g n r := by
  unfold coeffGrid
  rw [Nat.add_comm n r]
  simp only [crossingCoefficient]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · have hp := invariant_reflect i j
    dsimp only at hp
    rw [h.1] at hp
    have hc := congrArg (fun p : ℝ[X] => p.coeff n) hp
    simp only [coeff_reflect, revAt_le (Nat.le_add_left n r), Nat.add_sub_cancel] at hc
    rw [hc]
  · rfl

private theorem crossing_low (g : Coefficients) (d n : ℕ) (hd : 1 ≤ d) (hu : d ≤ 2) :
    crossingCoefficient g (2*d) n =
      g ⟨(d,0), by simp only [ge_iff_le]; omega⟩ * ((1 + X^2 + (1 + X)^2 : ℝ[X])^d).coeff n := by
  simp only [crossingCoefficient]
  rw [Finset.sum_eq_single_of_mem d (by rw [Finset.mem_range]; omega)]
  · rw [Finset.sum_eq_single_of_mem 0 (by simp)]
    · simp [show 2 ≤ 2*d by omega]
    · intro j _ hj
      exact dite_eq_right (by omega)
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    exact dite_eq_right (by omega)

/-- The prescribed normalization gives $a_{20}=2g_2$. -/
theorem coeffGrid_two (g : Coefficients) :
    coeffGrid g 2 0 = 2 * g ⟨(1,0), le_refl 2⟩ := by
  change crossingCoefficient g (2*1) 0 = _
  rw [crossing_low g 1 0 le_rfl (by decide)]
  norm_num [pow_two, mul_comm]

/-- The unique degree-four invariant gives the first crossing null relation. -/
theorem coeffGrid_four (g : Coefficients) :
    coeffGrid g 2 2 = 3 * coeffGrid g 4 0 := by
  change crossingCoefficient g (2*2) 2 = 3 * crossingCoefficient g (2*2) 0
  rw [crossing_low g 2 2 (by decide) le_rfl, crossing_low g 2 0 (by decide) le_rfl]
  have hp : (1 + X^2 + (1 + X)^2 : ℝ[X])^2 = 4 + 8*X + 12*X^2 + 8*X^3 + 4*X^4 := by
    ring
  rw [hp]
  norm_num [coeff_X, coeff_X_pow]
  ring

/-- Each grid entry depends continuously on finitely many coefficient coordinates. -/
theorem continuous_coeffGrid : Continuous coeffGrid := by
  refine continuous_pi fun r => continuous_pi fun n => ?_
  simp only [coeffGrid, crossingCoefficient]
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  by_cases h : 2*i + 3*j = r+n ∧ 2 ≤ r+n
  · simp only [dite_eq_left h]
    exact (continuous_apply _).mul continuous_const
  · simp only [dite_eq_right h]
    exact continuous_const

theorem coeffGrid_add (g h : Coefficients) :
    coeffGrid (g + h) = coeffGrid g + coeffGrid h := by
  funext r n
  simp only [coeffGrid, Pi.add_apply, crossingCoefficient, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [add_mul]

theorem coeffGrid_smul (c : ℝ) (g : Coefficients) :
    coeffGrid (c • g) = c • coeffGrid g := by
  funext r n
  simp only [coeffGrid, Pi.smul_apply, smul_eq_mul, crossingCoefficient, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [mul_assoc]

/-- Mass scaling acts by a single scalar in each homogeneous degree. -/
theorem coeffGrid_scaleMass (t : ℝ) (g : Coefficients) (r n : ℕ) :
    coeffGrid (scaleMass t g) r n =
      t ^ (2 - ((r+n : ℕ) : ℤ)) * coeffGrid g r n := by
  simp only [coeffGrid, crossingCoefficient, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · simp only [scaleMass, h.1, mul_assoc]
  · rw [mul_zero]

end ScalarHull
