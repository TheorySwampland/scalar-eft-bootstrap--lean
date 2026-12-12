import ScalarHull.Core
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A sign test for the three-mass face

On masses 1, 2 and 3, a common cubic shift kills the crossed-channel part
of every dispersive row. The surviving grid is symmetric and has three
geometric modes in each variable. Eliminating two modes gives a continuous
linear functional that detects a negative double residue.

This argument works with angular moment rows alone. It neither reconstructs
a limiting spectral measure nor assumes uniqueness of its spin data.
-/

noncomputable section

open Filter Topology

namespace ScalarHull

/-! ## The crossed-channel recurrence -/

private def kernel (z : ℝ) (r d : ℕ) : ℝ :=
  ((r + d).choose d : ℝ) * (-1 : ℝ) ^ (r + d) * z ^ d

private lemma kernel_step (z : ℝ) (r d : ℕ) :
    kernel z (r+1) (d+1) + kernel z r (d+1) + z * kernel z (r+1) d = 0 := by
  unfold kernel
  rw [show r+1+(d+1) = r+d+1+1 by omega, show r+(d+1) = r+d+1 by omega,
    show r+1+d = r+d+1 by omega, Nat.choose_succ_succ', Nat.cast_add]
  simp only [pow_succ]
  ring

private def tailAt (z : ℝ) (h : ℕ → ℝ) (r n : ℕ) : ℝ :=
  ∑ a ∈ Finset.range (n+1), kernel z r (n-a) * h a

private lemma tail_step (z : ℝ) (h : ℕ → ℝ) (r n : ℕ) :
    tailAt z h (r+1) (n+1) + tailAt z h r (n+1) + z * tailAt z h (r+1) n = 0 := by
  have he : kernel z (r+1) 0 + kernel z r 0 = 0 := by
    simp [kernel, pow_succ]
  have hi :
      (∑ a ∈ Finset.range (n+1), kernel z (r+1) (n+1-a) * h a) +
      (∑ a ∈ Finset.range (n+1), kernel z r (n+1-a) * h a) +
      z * (∑ a ∈ Finset.range (n+1), kernel z (r+1) (n-a) * h a) = 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro a ha
    have := Finset.mem_range.mp ha
    rw [show n+1-a = n-a+1 by omega]
    linear_combination h a * kernel_step z r (n-a)
  unfold tailAt
  rw [Finset.sum_range_succ _ (n+1), Finset.sum_range_succ _ (n+1), Nat.sub_self]
  linear_combination hi + h (n+1) * he

private def direct (z : ℝ) (h : ℕ → ℝ) : Grid :=
  fun r n => z ^ r * h n

private def crossed (z : ℝ) (h : ℕ → ℝ) : Grid :=
  fun r n => z ^ r * tailAt z h (r+2) n

private lemma pole_split (z : ℝ) (h : ℕ → ℝ) :
    (fun r n => pole z h (r+2) n) = direct z h + crossed z h := by
  funext r n
  simp only [Pi.add_apply, direct, crossed, tailAt, pole, Nat.add_sub_cancel, mul_add]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  have := Finset.mem_range.mp ha
  unfold kernel
  rw [show r+2+n-a = r+2+(n-a) by omega]

/-! ## Multiplication by the three crossed denominators

All shifts use forward indices. Thus step i a r n is the coefficient of
degree (r+1,n+1) in the product by i+s+u.
-/

private def step (i : ℝ) (a : Grid) : Grid :=
  fun r n => i * a (r+1) (n+1) + a r (n+1) + a (r+1) n

private def rowStep (k : ℝ) (h : ℕ → ℝ) : ℕ → ℝ :=
  fun n => k * h (n+1) + h n

private def filtered (a : Grid) : Grid :=
  step 1 (step 2 (step 3 a))

private def row (i : ℝ) (h : ℕ → ℝ) : ℕ → ℝ :=
  rowStep (1+i) (rowStep (2+i) (rowStep (3+i) h))

private lemma step_add (i : ℝ) (a b : Grid) :
    step i (a+b) = step i a + step i b := by
  funext r n
  simp only [step, Pi.add_apply]
  ring

private lemma step_smul (i c : ℝ) (a : Grid) :
    step i (c • a) = c • step i a := by
  funext r n
  simp only [step, Pi.smul_apply, smul_eq_mul]
  ring

private lemma step_zero (i : ℝ) : step i 0 = 0 := by
  funext r n
  simp [step]

private lemma step_comm (i j : ℝ) (a : Grid) :
    step i (step j a) = step j (step i a) := by
  funext r n
  simp only [step]
  ring

private lemma filtered_add (a b : Grid) :
    filtered (a+b) = filtered a + filtered b := by
  simp only [filtered, step_add]

private lemma filtered_smul (c : ℝ) (a : Grid) :
    filtered (c • a) = c • filtered a := by
  simp only [filtered, step_smul]

private lemma step_crossed {i z : ℝ} (hi : i * z = 1) (h : ℕ → ℝ) :
    step i (crossed z h) = 0 := by
  funext r n
  simp only [step, crossed, Pi.zero_apply, pow_succ]
  change i * (z ^ r * z * tailAt z h (r+2+1) (n+1)) +
    z ^ r * tailAt z h (r+2) (n+1) + z ^ r * z * tailAt z h (r+2+1) n = 0
  linear_combination z ^ r * tail_step z h (r+2) n +
    z ^ r * tailAt z h (r+2+1) (n+1) * hi

private lemma filtered_crossed {i z : ℝ} (hi : i * z = 1)
    (hs : i = 1 ∨ i = 2 ∨ i = 3) (h : ℕ → ℝ) :
    filtered (crossed z h) = 0 := by
  unfold filtered
  rcases hs with rfl | rfl | rfl
  · rw [step_comm 1 2, step_comm 1 3, step_crossed hi, step_zero, step_zero]
  · rw [step_comm 2 3, step_crossed hi, step_zero, step_zero]
  · rw [step_crossed hi, step_zero, step_zero]

private lemma step_direct {i z : ℝ} (hi : i * z = 1) (k : ℝ) (h : ℕ → ℝ) :
    step k (direct z h) = z • direct z (rowStep (k+i) h) := by
  funext r n
  simp only [step, direct, rowStep, Pi.smul_apply, smul_eq_mul, pow_succ]
  linear_combination -(z ^ r * h (n+1)) * hi

private lemma filtered_pole {i z : ℝ} (hi : i * z = 1)
    (hs : i = 1 ∨ i = 2 ∨ i = 3) (h : ℕ → ℝ) :
    filtered (fun r n => pole z h (r+2) n) = (z^3) • direct z (row i h) := by
  rw [pole_split, filtered_add, filtered_crossed hi hs, add_zero]
  unfold filtered
  rw [step_direct hi, step_smul, step_direct hi, step_smul, step_smul, step_direct hi]
  funext r n
  simp only [Pi.smul_apply, smul_eq_mul, row]
  ring

private lemma step_symmetric {a : Grid}
    (hs : ∀ r n, 2 ≤ r → 2 ≤ n → a r n = a n r) (i : ℝ)
    (r n : ℕ) (hr : 2 ≤ r) (hn : 2 ≤ n) :
    step i a r n = step i a n r := by
  unfold step
  rw [hs (r+1) (n+1) (by omega) (by omega), hs r (n+1) hr (by omega),
    hs (r+1) n (by omega) hn]
  ring

private lemma filtered_symmetric {a : Grid}
    (hs : ∀ r n, 2 ≤ r → 2 ≤ n → a r n = a n r) :
    ∀ r n, 2 ≤ r → 2 ≤ n → filtered a r n = filtered a n r :=
  step_symmetric (step_symmetric (step_symmetric hs 3) 2) 1

/-! ## Two mode eliminations -/

private def probe (a : Grid) (c d : ℝ) (n : ℕ) : ℝ :=
  filtered a 2 n - c * filtered a 3 n + d * filtered a 4 n

private def component (i c d : ℝ) (h : ℕ → ℝ) : ℝ :=
  row i h 2 - c * row i h 3 + d * row i h 4

/-- A continuous linear test involving only powers of s and u between 2 and 7. -/
def test (a : Grid) : ℝ :=
  -32 * (probe a 3 2 2 - 4 * probe a 3 2 3 + 3 * probe a 3 2 4)

/-- On the three-mass face the same test uses only the mass-two angular row. -/
def rowTest (h : ℕ → ℝ) : ℝ :=
  h 2 + 9 * h 3 + 13 * h 4 - 57 * h 5 - 86 * h 6 + 120 * h 7

private lemma component_two (h : ℕ → ℝ) : component 2 3 2 h = rowTest h := by
  norm_num [component, row, rowStep, rowTest]
  ring

section ThreeMass

variable {a : Grid} {x y z : ℕ → ℝ}
  (ha : ∀ r n, 2 ≤ r →
    a r n = pole 1 x r n + pole (1/2) y r n + pole (1/3) z r n)
  (hs : ∀ r n, 2 ≤ r → 2 ≤ n → a r n = a n r)

include ha in
private lemma filtered_modes (r n : ℕ) :
    filtered a (r+2) n = row 1 x n + (1/2)^(r+3) * row 2 y n +
      (1/3)^(r+3) * row 3 z n := by
  have hh : (fun r n => a (r+2) n) = (fun r n => pole 1 x (r+2) n) +
      (fun r n => pole (1/2) y (r+2) n) + (fun r n => pole (1/3) z (r+2) n) := by
    funext r n
    exact ha (r+2) n (by omega)
  change filtered (fun r n => a (r+2) n) r n = _
  rw [hh, filtered_add, filtered_add,
    filtered_pole (i := 1) (z := 1) (by norm_num) (by simp),
    filtered_pole (i := 2) (z := 1/2) (by norm_num) (by simp),
    filtered_pole (i := 3) (z := 1/3) (by norm_num) (by simp)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, direct, pow_add, one_pow]
  ring

include ha hs in
private lemma probe_modes (c d : ℝ) (n : ℕ) :
    probe a c d (n+2) = component 1 c d x + (1/2)^(n+3) * component 2 c d y +
      (1/3)^(n+3) * component 3 c d z := by
  unfold probe
  rw [filtered_symmetric hs 2 (n+2) (by decide) (by omega),
    filtered_symmetric hs 3 (n+2) (by decide) (by omega),
    filtered_symmetric hs 4 (n+2) (by decide) (by omega),
    filtered_modes ha, filtered_modes ha, filtered_modes ha]
  unfold component
  ring

include ha in
private lemma probe_light (n : ℕ) : probe a 5 6 n = 2 * row 1 x n := by
  change filtered a (0+2) n - 5 * filtered a (1+2) n + 6 * filtered a (2+2) n = _
  rw [filtered_modes ha 0, filtered_modes ha 1, filtered_modes ha 2]
  ring

include ha in
private lemma probe_heavy (n : ℕ) : probe a 3 2 n = 2/243 * row 3 z n := by
  change filtered a (0+2) n - 3 * filtered a (1+2) n + 2 * filtered a (2+2) n = _
  rw [filtered_modes ha 0, filtered_modes ha 1, filtered_modes ha 2]
  ring

include ha hs in
/-- The finite grid test extracts a combination of mass-two angular moments. -/
theorem test_eq_rowTest : test a = rowTest y := by
  change -32 * (probe a 3 2 (0+2) - 4 * probe a 3 2 (1+2) + 3 * probe a 3 2 (2+2)) = _
  rw [probe_modes ha hs 3 2 0, probe_modes ha hs 3 2 1, probe_modes ha hs 3 2 2,
    component_two]
  ring

include ha hs in
/-- The lightest row cannot be nonzero at degree two and vanish from degree three on. -/
theorem light_two_eq_zero (hx : ∀ n, 3 ≤ n → x n = 0) : x 2 = 0 := by
  have hrec : probe a 5 6 2 = 6 * probe a 5 6 5 - 11 * probe a 5 6 4 +
      6 * probe a 5 6 3 := by
    change probe a 5 6 (0+2) = 6 * probe a 5 6 (3+2) - 11 * probe a 5 6 (2+2) +
      6 * probe a 5 6 (1+2)
    rw [probe_modes ha hs 5 6 0, probe_modes ha hs 5 6 3,
      probe_modes ha hs 5 6 2, probe_modes ha hs 5 6 1]
    ring
  simp only [probe_light ha, row, rowStep] at hrec
  norm_num [hx 3 (by decide), hx 4 (by decide), hx 5 (by decide),
    hx 6 (by decide), hx 7 (by decide), hx 8 (by decide)] at hrec
  linarith

include ha hs in
/-- If the lightest row vanishes, positivity of the heaviest row forces the test
to be nonnegative. All orders of the heavy row enter the limit here. -/
theorem test_nonneg (hx : ∀ n, x n = 0) (hz : ∀ n, 0 ≤ z n) : 0 ≤ test a := by
  rw [test_eq_rowTest ha hs]
  have h0 : component 1 3 2 x = 0 := by simp [component, row, rowStep, hx]
  have ht : Tendsto (fun n : ℕ => rowTest y + (2/3 : ℝ)^(n+3) * component 3 3 2 z)
      atTop (𝓝 (rowTest y)) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2/3 : ℝ))
      (by norm_num) (by norm_num)
    simp_rw [pow_add]
    simpa using ((hpow.mul_const ((2/3 : ℝ)^3)).mul_const (component 3 3 2 z)).const_add
      (rowTest y)
  apply ge_of_tendsto' ht
  intro n
  apply nonneg_of_mul_nonneg_right _ (show (0 : ℝ) < (1/2)^(n+3) by positivity)
  rw [mul_add, ← mul_assoc, ← mul_pow, show (1/2:ℝ)*(2/3) = 1/3 by norm_num]
  have hm := probe_modes ha hs 3 2 n
  rw [h0, zero_add, component_two] at hm
  rw [← hm, probe_heavy ha]
  have hr : ∀ k : ℝ, 0 ≤ k → ∀ h : ℕ → ℝ, (∀ t, 0 ≤ h t) →
      ∀ t, 0 ≤ rowStep k h t :=
    fun _ hk _ hh t => add_nonneg (mul_nonneg hk (hh (t+1))) (hh t)
  exact mul_nonneg (by norm_num) (hr _ (by norm_num) _
    (hr _ (by norm_num) _ (hr _ (by norm_num) _ hz)) (n+2))

end ThreeMass

/-! ## Compatibility with the outer closed convex hull -/

theorem test_add (a b : Grid) : test (a+b) = test a + test b := by
  simp only [test, probe, filtered_add, Pi.add_apply]
  ring

theorem test_smul (c : ℝ) (a : Grid) : test (c • a) = c * test a := by
  simp only [test, probe, filtered_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem test_zero : test 0 = 0 := by
  simpa using test_smul 0 0

private lemma continuous_eval (r n : ℕ) : Continuous (fun a : Grid => a r n) :=
  (continuous_apply n).comp (continuous_apply r)

private lemma continuous_step (i : ℝ) : Continuous (step i) := by
  apply continuous_pi
  intro r
  apply continuous_pi
  intro n
  exact ((continuous_const.mul (continuous_eval (r+1) (n+1))).add
    (continuous_eval r (n+1))).add (continuous_eval (r+1) n)

private lemma continuous_probe (c d : ℝ) (n : ℕ) : Continuous (fun a => probe a c d n) := by
  have hf (r : ℕ) : Continuous (fun a => filtered a r n) :=
    (continuous_eval r n).comp
      ((continuous_step 1).comp ((continuous_step 2).comp (continuous_step 3)))
  exact ((hf 2).sub (continuous_const.mul (hf 3))).add (continuous_const.mul (hf 4))

theorem continuous_test : Continuous test :=
  continuous_const.mul (((continuous_probe 3 2 2).sub
    (continuous_const.mul (continuous_probe 3 2 3))).add (continuous_const.mul (continuous_probe 3 2 4)))

end ScalarHull
