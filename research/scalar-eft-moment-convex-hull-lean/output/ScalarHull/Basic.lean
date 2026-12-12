import ScalarHull.Core
import Mathlib.Data.Nat.Choose.Cast

/-! # The nonnegative kernel underlying the signed equations

The conversion uses the stipulated factorial quotient including the zero tail.
The two forms of the moment equation below are pointwise and then integrated.
-/
noncomputable section

open MeasureTheory ResearchAtlas.Atlas0102ScalarEftMomentConvexHull
open scoped BigOperators

namespace ScalarHull

theorem legendreCoefficient_eq_choose (j n : ℕ) :
    legendreCoefficient j n = (j.choose n : ℝ) * ((j+n).choose n : ℝ) := by
  unfold legendreCoefficient
  by_cases hn : n ≤ j
  · rw [ite_eq_left hn, div_eq_iff (by positivity)]
    have he : j.choose n * (j+n).choose n * ((j-n).factorial * n.factorial^2)
        = (j+n).factorial := by
      rw [← Nat.add_choose_mul_factorial_mul_factorial j n,
          ← Nat.choose_mul_factorial_mul_factorial hn]
      ring
    exact_mod_cast he.symm
  · rw [ite_eq_right hn, Nat.choose_eq_zero_of_lt (lt_of_not_ge hn), Nat.cast_zero, zero_mul]

theorem legendreCoefficient_nonneg (j n : ℕ) : 0 ≤ legendreCoefficient j n := by
  rw [legendreCoefficient_eq_choose]
  positivity

theorem invMass_pos (x : SpectralPoint) : 0 < invMass x :=
  inv_pos.mpr (zero_lt_one.trans_le x.2.property)

theorem invMass_le_one (x : SpectralPoint) : invMass x ≤ 1 :=
  inv_le_one_of_one_le₀ x.2.property

theorem measurable_invMass : Measurable invMass :=
  (measurable_subtypeVal.comp measurable_snd).inv

theorem measurable_wave (n : ℕ) : Measurable (wave n) := by
  have hj : Measurable (fun i : ℕ => legendreCoefficient (2 * (i+1)) n) :=
    measurable_of_countable _
  exact (measurable_invMass.pow_const n).mul (hj.comp measurable_fst)

theorem wave_nonneg (n : ℕ) (x : SpectralPoint) : 0 ≤ wave n x :=
  mul_nonneg (pow_nonneg (invMass_pos x).le _) (legendreCoefficient_nonneg _ _)

@[simp] theorem wave_zero (x : SpectralPoint) : wave 0 x = 1 := by
  simp [wave, legendreCoefficient_eq_choose]

theorem wave_one (x : SpectralPoint) :
    wave 1 x = invMass x * ((spin x : ℝ) * (spin x + 1)) := by
  simp [wave, legendreCoefficient_eq_choose]

theorem wave_two (x : SpectralPoint) :
    wave 2 x = (wave 1 x ^ 2 - 2 * invMass x * wave 1 x) / 4 := by
  rw [wave_one]
  unfold wave
  rw [legendreCoefficient_eq_choose, Nat.cast_choose_two, Nat.cast_choose_two]
  push_cast
  ring

theorem wave_one_lower (x : SpectralPoint) : 6 * invMass x ≤ wave 1 x := by
  have hs : 2 ≤ (spin x : ℝ) := by exact_mod_cast (show 2 ≤ spin x by unfold spin; omega)
  rw [wave_one, mul_comm 6]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (invMass_pos x).le

theorem wave_two_lower (x : SpectralPoint) : invMass x * wave 1 x ≤ wave 2 x := by
  rw [wave_two]
  nlinarith [mul_le_mul_of_nonneg_right (wave_one_lower x) (wave_nonneg 1 x)]

theorem integrable_mix_of_wave {p : Measure SpectralPoint} {n : ℕ}
    (h : Integrable (wave n) p) (d : ℕ) :
    Integrable (fun x => invMass x ^ d * wave n x) p := by
  apply h.bdd_mul (c := 1) (measurable_invMass.pow_const d).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (pow_nonneg (invMass_pos x).le d)]
    exact pow_le_one₀ (invMass_pos x).le (invMass_le_one x)

theorem mass_zpow (a : ℝ) (k : ℕ) (hk : 2 ≤ k) :
    a ^ (2 - (k : ℤ)) = (a⁻¹) ^ (k-2) := by
  rw [show 2 - (k : ℤ) = -((k-2 : ℕ) : ℤ) by omega,
    zpow_neg, zpow_natCast, inv_pow]

theorem moment_eq_disp (r n : ℕ) (hr : 2 ≤ r) (x : SpectralPoint) :
    moment (r+n) n x = disp (fun d a => invMass x ^ d * wave a x) r n := by
  rw [moment, mass_zpow _ _ (by omega)]
  change invMass x ^ (r+n-2) * angularKernel (spin x) (r+n) n = _
  unfold angularKernel disp wave
  simp only [mul_add, add_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_self, ite_true,
    Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul]
  congr 1
  · rw [← mul_assoc, ← pow_add, show r - 2 + n = r + n - 2 by omega]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have h : a ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
    rw [← mul_assoc (invMass x ^ _) (invMass x ^ a), ← pow_add,
      show r - 2 + (n - a) + a = r + n - 2 by omega]
    ring

theorem integral_moment_eq_disp {p : Measure SpectralPoint}
    (hw : ∀ n, Integrable (wave n) p) (r n : ℕ) (hr : 2 ≤ r) :
    Integrable (moment (r+n) n) p ∧
      (∫ x, moment (r+n) n x ∂p) = disp (mixed p) r n := by
  rw [funext (moment_eq_disp r n hr)]
  let c : ℕ → ℝ := fun a => ((r+n-a).choose (n-a) : ℝ) * (-1 : ℝ) ^ (r+n-a)
  have ht : ∀ a ∈ Finset.range (n+1),
      Integrable (fun x => c a * (invMass x ^ (r-2+(n-a)) * wave a x)) p :=
    fun a _ => (integrable_mix_of_wave (hw a) _).const_mul (c a)
  have hs := integrable_finsetSum _ ht
  have hi := integrable_mix_of_wave (hw n) (r-2)
  refine ⟨hi.add hs, ?_⟩
  unfold disp mixed
  rw [integral_add hi hs, integral_finsetSum _ ht]
  simp only [integral_const_mul, c]

theorem feasible_disp {g : Coefficients} {p : Measure SpectralPoint}
    (h : Feasible g p) (hw : ∀ n, Integrable (wave n) p) (r n : ℕ) (hr : 2 ≤ r) :
    coeffGrid g r n = disp (mixed p) r n :=
  (h.2.2 (r+n) n (by omega) (by omega)).2.trans (integral_moment_eq_disp hw r n hr).2

end ScalarHull
