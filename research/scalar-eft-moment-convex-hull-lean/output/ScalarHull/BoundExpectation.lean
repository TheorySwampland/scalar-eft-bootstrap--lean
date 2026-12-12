import ScalarHull.Core

/-!
# Uniform bounds on signed expectations

For fixed angular orders, (F3) bounds a signed difference by giving its integral
exactly. We retain integrability in the bound, so that finite linear combinations
of such differences can be used before any separate bounds on spin are known.
-/

noncomputable section

open MeasureTheory ResearchAtlas.Atlas0102ScalarEftMomentConvexHull

namespace ScalarHull

/-- Absolute integrability and a uniform bound on the absolute value of the integral
over the entire raw feasible class. -/
def UniformExpectation (f : SpectralPoint → ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ (g : Coefficients) (p : Measure SpectralPoint), Feasible g p →
    Integrable f p ∧ |∫ x, f x ∂p| ≤ B

namespace UniformExpectation

variable {f h : SpectralPoint → ℝ}

theorem integrable (hf : UniformExpectation f) {g : Coefficients} {p : Measure SpectralPoint}
    (hp : Feasible g p) : Integrable f p := by
  obtain ⟨_, _, hb⟩ := hf
  exact (hb g p hp).1

theorem bound (hf : UniformExpectation f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (g : Coefficients) (p : Measure SpectralPoint), Feasible g p →
      (∫ x, f x ∂p) ≤ B := by
  obtain ⟨B, hB, hb⟩ := hf
  exact ⟨B, hB, fun g p hp => (le_abs_self _).trans (hb g p hp).2⟩

theorem const (c : ℝ) : UniformExpectation (fun _ => c) := by
  refine ⟨|c|, abs_nonneg _, fun _ p hp => ?_⟩
  let : IsProbabilityMeasure p := ⟨hp.2.1⟩
  exact ⟨integrable_const _, by simp⟩

theorem add (hf : UniformExpectation f) (hh : UniformExpectation h) :
    UniformExpectation (fun x => f x + h x) := by
  obtain ⟨B, hB, hb⟩ := hf
  obtain ⟨C, hC, hc⟩ := hh
  refine ⟨B + C, add_nonneg hB hC, fun g p hp => ?_⟩
  obtain ⟨fi, fb⟩ := hb g p hp
  obtain ⟨hi, hhb⟩ := hc g p hp
  refine ⟨fi.add hi, ?_⟩
  rw [integral_add fi hi]
  exact (abs_add_le _ _).trans (add_le_add fb hhb)

theorem const_mul (hf : UniformExpectation f) (c : ℝ) :
    UniformExpectation (fun x => c * f x) := by
  obtain ⟨B, hB, hb⟩ := hf
  refine ⟨|c| * B, mul_nonneg (abs_nonneg _) hB, fun g p hp => ?_⟩
  obtain ⟨fi, fb⟩ := hb g p hp
  refine ⟨fi.const_mul c, ?_⟩
  rw [integral_const_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left fb (abs_nonneg c)

theorem sub (hf : UniformExpectation f) (hh : UniformExpectation h) :
    UniformExpectation (fun x => f x - h x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (hh.const_mul (-1))

theorem finsetSum {ι : Type*} (s : Finset ι) {F : ι → SpectralPoint → ℝ}
    (hF : ∀ i ∈ s, UniformExpectation (F i)) :
    UniformExpectation (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

theorem mono_nonneg (hh : UniformExpectation h) (hm : Measurable f)
    (hn : ∀ x, 0 ≤ f x) (hl : ∀ x, f x ≤ h x) : UniformExpectation f := by
  obtain ⟨B, hB, hb⟩ := hh
  refine ⟨B, hB, fun g p hp => ?_⟩
  obtain ⟨hi, hhb⟩ := hb g p hp
  have fi := hi.mono_nonneg hm.aestronglyMeasurable (ae_of_all p hn) (ae_of_all p hl)
  refine ⟨fi, ?_⟩
  rw [abs_of_nonneg (integral_nonneg hn)]
  exact (integral_mono fi hi hl).trans ((le_abs_self _).trans hhb)

end UniformExpectation

/-- The factorial formula satisfies the raising recurrence even when either
coefficient is in its prescribed zero tail. -/
theorem legendreCoefficient_step (j n : ℕ) :
    ((n : ℝ) + 1) ^ 2 * legendreCoefficient j (n + 1) =
      ((j : ℝ) * (j + 1) - (n : ℝ) * (n + 1)) * legendreCoefficient j n := by
  rcases lt_trichotomy j n with h | h | h
  · simp [legendreCoefficient, not_le.mpr h, show ¬n + 1 ≤ j by omega]
  · subst j
    simp [legendreCoefficient]
  · have hd : (j - n).factorial = (j - n) * (j - (n + 1)).factorial := by
      rw [show j - n = j - (n + 1) + 1 by omega, Nat.factorial_succ]
    simp only [legendreCoefficient, ite_eq_left (show n + 1 ≤ j by omega), ite_eq_left h.le,
      ← Nat.add_assoc, Nat.factorial_succ, hd]
    push_cast [Nat.cast_sub h.le]
    have hd' : (j : ℝ) - n ≠ 0 := ne_of_gt (sub_pos.mpr (Nat.cast_lt.mpr h))
    have h₁ : ((j - (n + 1)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h₂ : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
    ring

end ScalarHull
