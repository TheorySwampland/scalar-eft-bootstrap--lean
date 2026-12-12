import ScalarHull.Basic
import ScalarHull.BoundExpectation
import ScalarHull.Crossing

/-!
# Uniform angular moment estimates, Atlas 0102 (B1) and (B2)

Write X = wave 1 = j(j+1)/y. A completed square in the degree-four null
equation proves integrability and the bound 64 for X² in a single step.
For higher orders the top term in the signed equation is twice the next
nonnegative wave. The factorial recurrence then bounds products by powers
of X. The estimates use the original measure throughout.
-/

noncomputable section

open MeasureTheory ResearchAtlas.Atlas0102ScalarEftMomentConvexHull

namespace ScalarHull

/-- The crossing null relation of degree four, before integration. -/
theorem fourth_null_eq (x : SpectralPoint) :
    moment 4 2 x - 3 * moment 4 0 x =
      wave 1 x ^ 2 / 2 - 4 * invMass x * wave 1 x := by
  rw [moment_eq_disp 2 2 le_rfl x, moment_eq_disp 4 0 (by decide) x]
  norm_num [disp, Finset.sum_range_succ, Nat.choose, wave_two]
  ring

theorem fourth_null {g : Coefficients} {p : Measure SpectralPoint} (h : Feasible g p) :
    Integrable (fun x => moment 4 2 x - 3 * moment 4 0 x) p ∧
      (∫ x, moment 4 2 x - 3 * moment 4 0 x ∂p) = 0 := by
  obtain ⟨hi, he⟩ := h.2.2 4 2 (by decide) (by decide)
  obtain ⟨hj, hf⟩ := h.2.2 4 0 (by decide) (by decide)
  refine ⟨hi.sub (hj.const_mul 3), ?_⟩
  rw [integral_sub hi (hj.const_mul 3), integral_const_mul, ← he, ← hf]
  exact sub_eq_zero.mpr (coeffGrid_four g)

/-- Baseline (B1), with no prior integrability assumption on the square. -/
theorem wave_one_sq_bound {g : Coefficients} {p : Measure SpectralPoint}
    (h : Feasible g p) :
    Integrable (fun x => wave 1 x ^ 2) p ∧ (∫ x, wave 1 x ^ 2 ∂p) ≤ 64 := by
  let : IsProbabilityMeasure p := ⟨h.2.1⟩
  obtain ⟨hi, he⟩ := fourth_null h
  have hu : Integrable (fun x => 4 * (moment 4 2 x - 3 * moment 4 0 x) + 64) p :=
    (hi.const_mul 4).add (integrable_const _)
  have hp (x : SpectralPoint) :
      wave 1 x ^ 2 ≤ 4 * (moment 4 2 x - 3 * moment 4 0 x) + 64 := by
    rw [fourth_null_eq]
    nlinarith [sq_nonneg (wave 1 x - 8),
      mul_le_of_le_one_left (wave_nonneg 1 x) (invMass_le_one x)]
  have hsq := hu.mono_nonneg ((measurable_wave 1).pow_const 2).aestronglyMeasurable
    (ae_of_all p fun x => sq_nonneg _) (ae_of_all p hp)
  refine ⟨hsq, (integral_mono hsq hu hp).trans ?_⟩
  rw [integral_add (hi.const_mul 4) (integrable_const 64), integral_const_mul, he]
  simp

theorem wave_one_bound {g : Coefficients} {p : Measure SpectralPoint}
    (h : Feasible g p) :
    Integrable (wave 1) p ∧ (∫ x, wave 1 x ∂p) ≤ 8 := by
  let : IsProbabilityMeasure p := ⟨h.2.1⟩
  obtain ⟨hi, hb⟩ := wave_one_sq_bound h
  have hu : Integrable (fun x => (1/16 : ℝ) * wave 1 x ^ 2 + 4) p :=
    (hi.const_mul _).add (integrable_const _)
  have hp (x : SpectralPoint) : wave 1 x ≤ 1 / 16 * wave 1 x ^ 2 + 4 := by
    nlinarith [sq_nonneg (wave 1 x - 8)]
  have hf := hu.mono_nonneg (measurable_wave 1).aestronglyMeasurable
    (ae_of_all p (wave_nonneg 1)) (ae_of_all p hp)
  refine ⟨hf, (integral_mono hf hu hp).trans ?_⟩
  rw [integral_add (hi.const_mul _) (integrable_const 4), integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  linarith

/-- Exact identity in (B1), after both sides have been shown integrable. -/
theorem wave_one_sq_eq {g : Coefficients} {p : Measure SpectralPoint} (h : Feasible g p) :
    (∫ x, wave 1 x ^ 2 ∂p) = 8 * ∫ x, invMass x * wave 1 x ∂p := by
  have hi := (wave_one_sq_bound h).1
  have hj : Integrable (fun x => invMass x * wave 1 x) p := by
    simpa using integrable_mix_of_wave (wave_one_bound h).1 1
  have he := (fourth_null h).2
  simp_rw [fourth_null_eq, show ∀ x, 4 * invMass x * wave 1 x =
    4 * (invMass x * wave 1 x) from fun x => mul_assoc _ _ _] at he
  rw [integral_sub (hi.div_const 2) (hj.const_mul 4), integral_div, integral_const_mul] at he
  linarith

private theorem uniform_wave_one : UniformExpectation (wave 1) := by
  refine ⟨8, by norm_num, fun _ _ hp => ?_⟩
  rw [abs_of_nonneg (integral_nonneg (wave_nonneg 1))]
  exact wave_one_bound hp

private theorem uniform_wave_two : UniformExpectation (wave 2) := by
  have hsq : UniformExpectation (fun x => wave 1 x ^ 2) := by
    refine ⟨64, by norm_num, fun _ _ hp => ?_⟩
    rw [abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact wave_one_sq_bound hp
  refine hsq.mono_nonneg (measurable_wave 2) (wave_nonneg 2) fun x => ?_
  rw [wave_two]
  nlinarith [mul_nonneg (invMass_pos x).le (wave_nonneg 1 x)]

private theorem uniform_damped {f : SpectralPoint → ℝ} (hf : UniformExpectation f)
    (hm : Measurable f) (hn : ∀ x, 0 ≤ f x) (d : ℕ) :
    UniformExpectation (fun x => invMass x ^ d * f x) :=
  hf.mono_nonneg ((measurable_invMass.pow_const d).mul hm)
    (fun x => mul_nonneg (pow_nonneg (invMass_pos x).le _) (hn x))
    (fun x => mul_le_of_le_one_left (hn x)
      (pow_le_one₀ (invMass_pos x).le (invMass_le_one x)))

private def backTerm (r n a : ℕ) (x : SpectralPoint) : ℝ :=
  ((r+n-a).choose (n-a) : ℝ) * (-1 : ℝ) ^ (r+n-a) *
    (invMass x ^ (r-2+(n-a)) * wave a x)

private theorem uniform_back (r n a : ℕ) (ha : UniformExpectation (wave a)) :
    UniformExpectation (backTerm r n a) :=
  (uniform_damped ha (measurable_wave a) (wave_nonneg a) _).const_mul _

private theorem moment_leading (n : ℕ) (x : SpectralPoint) :
    moment (2+n) n x = 2 * wave n x + ∑ a ∈ Finset.range n, backTerm 2 n a x := by
  rw [moment_eq_disp 2 n le_rfl, disp, Finset.sum_range_succ]
  simp only [backTerm, Nat.sub_self, Nat.add_sub_cancel, Nat.choose_zero_right,
    Nat.cast_one, show 2 - 2 + 0 = 0 from rfl, pow_zero, one_mul]
  ring

private theorem uniform_higher_null (n : ℕ) (hn : 2 ≤ n) :
    UniformExpectation (fun x => moment (2+n) n x - moment (n+2) 2 x) := by
  refine ⟨0, le_rfl, fun g p h => ?_⟩
  obtain ⟨hi, he⟩ := h.2.2 (2+n) n (by omega) (by omega)
  obtain ⟨hj, hf⟩ := h.2.2 (n+2) 2 (by omega) (by omega)
  refine ⟨hi.sub hj, ?_⟩
  rw [integral_sub hi hj, ← he, ← hf]
  exact le_of_eq (by rw [show crossingCoefficient g (2+n) n =
    crossingCoefficient g (n+2) 2 from coeffGrid_symm g 2 n, sub_self, abs_zero])

private theorem uniform_step (n : ℕ) (hn : 2 < n)
    (ih : ∀ a < n, UniformExpectation (wave a)) : UniformExpectation (wave n) := by
  have hl : UniformExpectation (fun x => ∑ a ∈ Finset.range n, backTerm 2 n a x) :=
    UniformExpectation.finsetSum (Finset.range n) (F := backTerm 2 n)
      fun a ha => uniform_back 2 n a (ih a (Finset.mem_range.mp ha))
  have hr : UniformExpectation (moment (n+2) 2) := by
    rw [funext (moment_eq_disp n 2 hn.le)]
    refine (uniform_damped (ih 2 hn) (measurable_wave 2) (wave_nonneg 2) (n-2)).add ?_
    exact UniformExpectation.finsetSum (Finset.range (2+1)) (F := backTerm n 2)
      fun a ha => uniform_back n 2 a (ih a (lt_of_lt_of_le (Finset.mem_range.mp ha) hn))
  have he : wave n = fun x => (1/2 : ℝ) *
      ((moment (2+n) n x - moment (n+2) 2 x) + moment (n+2) 2 x -
        ∑ a ∈ Finset.range n, backTerm 2 n a x) := by
    funext x
    rw [moment_leading]
    ring
  rw [he]
  exact (((uniform_higher_null n hn.le).add hr).sub hl).const_mul _

/-- The crossing null equations bound all nonnegative angular moments. -/
theorem uniform_wave (n : ℕ) : UniformExpectation (wave n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 2 < n
    · exact uniform_step n hn ih
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    · rw [show wave 0 = fun _ => 1 from funext wave_zero]; exact UniformExpectation.const 1
    · exact uniform_wave_one
    · exact uniform_wave_two

/-- Raising an index in the nonnegative angular basis multiplies by an affine
function of the spin Casimir. -/
theorem wave_step (n : ℕ) (x : SpectralPoint) :
    wave 1 x * wave n x =
      ((n : ℝ) + 1)^2 * wave (n+1) x + (n : ℝ) * (n+1) * (invMass x * wave n x) := by
  rw [wave_one]
  unfold wave
  rw [pow_succ]
  linear_combination -(invMass x ^ n * invMass x) * legendreCoefficient_step (spin x) n

theorem wave_le_one_pow (n : ℕ) (x : SpectralPoint) : wave n x ≤ wave 1 x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      wave (n+1) x ≤ ((n : ℝ)+1)^2 * wave (n+1) x := by
        exact le_mul_of_one_le_left (wave_nonneg _ _) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
      _ ≤ ((n : ℝ)+1)^2 * wave (n+1) x + (n : ℝ) * (n+1) * (invMass x * wave n x) := by
        exact le_add_of_nonneg_right
          (mul_nonneg (by positivity) (mul_nonneg (invMass_pos x).le (wave_nonneg n x)))
      _ = wave 1 x * wave n x := (wave_step n x).symm
      _ ≤ wave 1 x * wave 1 x ^ n := mul_le_mul_of_nonneg_left ih (wave_nonneg 1 x)
      _ = _ := (pow_succ' _ _).symm

/-- Every mixed product X^k times one angular wave is integrable with uniformly
bounded expectation. This proof uses only nonnegative coefficients. -/
theorem uniform_pow_mul_wave (k n : ℕ) :
    UniformExpectation (fun x => (wave 1 x) ^ k * wave n x) := by
  induction k generalizing n with
  | zero => simpa only [pow_zero, one_mul] using uniform_wave n
  | succ k ih =>
    have hz := uniform_damped (ih n)
      (((measurable_wave 1).pow_const k).mul (measurable_wave n))
      (fun x => mul_nonneg (pow_nonneg (wave_nonneg 1 x) _) (wave_nonneg n x)) 1
    have he : (fun x => wave 1 x ^ (k+1) * wave n x) =
        fun x => ((n : ℝ)+1)^2 * (wave 1 x ^ k * wave (n+1) x) +
          (n : ℝ) * (n+1) * (invMass x ^ 1 * (wave 1 x ^ k * wave n x)) := by
      funext x
      rw [pow_succ, mul_assoc, wave_step]
      ring
    rw [he]
    exact ((ih (n+1)).const_mul _).add (hz.const_mul _)

/-- The uniform all-order bound in (B2). -/
theorem uniform_wave_one_pow (n : ℕ) :
    UniformExpectation (fun x => wave 1 x ^ n) := by
  simpa only [wave_zero, mul_one] using uniform_pow_mul_wave n 0

/-- All positive integral powers of nonnegative angular moments have uniform
bounds. The same holds for zeroth powers by the unit mass normalization. -/
theorem uniform_wave_pow (n k : ℕ) :
    UniformExpectation (fun x => wave n x ^ k) := by
  refine (uniform_wave_one_pow (n*k)).mono_nonneg ((measurable_wave n).pow_const k)
    (fun x => pow_nonneg (wave_nonneg n x) k) fun x => ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (wave_nonneg n x) (wave_le_one_pow n x) k

theorem uniform_wave_sq (n : ℕ) : UniformExpectation (fun x => wave n x ^ 2) :=
  uniform_wave_pow n 2

theorem integrable_wave {g : Coefficients} {p : Measure SpectralPoint} (h : Feasible g p)
    (n : ℕ) : Integrable (wave n) p :=
  (uniform_wave n).integrable h

theorem wave_bound (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (g : Coefficients) (p : Measure SpectralPoint), Feasible g p →
      (∫ x, wave n x ∂p) ≤ B :=
  (uniform_wave n).bound

theorem integrable_wave_sq {g : Coefficients} {p : Measure SpectralPoint} (h : Feasible g p)
    (n : ℕ) : Integrable (fun x => wave n x ^ 2) p :=
  (uniform_wave_sq n).integrable h

theorem wave_sq_bound (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (g : Coefficients) (p : Measure SpectralPoint), Feasible g p →
      (∫ x, wave n x ^ 2 ∂p) ≤ B :=
  (uniform_wave_sq n).bound

end ScalarHull
