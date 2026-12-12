import ScalarHull.Bound
import ScalarHull.Exposure
import ScalarHull.Interpolation
import Mathlib.Topology.Order.Compact

/-! # Compactification by nonnegative mixed moments

Tychonoff applies to the full array. Passing to its closure preserves inequalities
on finite lists of entries. A zero forward defect yields the cubic recurrence in
every row by testing against all real multiples of the exposing polynomial.
-/

noncomputable section
open MeasureTheory ResearchAtlas.Atlas0102ScalarEftMomentConvexHull

namespace ScalarHull

/-- Spectral coordinates, before taking any coefficient projection. -/
def rawGrid : Set Grid :=
  {m | ∃ (g : Coefficients) (p : Measure SpectralPoint), Feasible g p ∧ m = mixed p}

theorem mixed_bound (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (g : Coefficients) (p : Measure SpectralPoint), Feasible g p →
      ∀ d : ℕ, mixed p d n ∈ Set.Icc 0 B := by
  obtain ⟨B, hB, hb⟩ := wave_bound n
  refine ⟨B, hB, fun g p hp d => ?_⟩
  have hi := integrable_wave hp n
  exact ⟨integral_nonneg fun x => mul_nonneg (pow_nonneg (invMass_pos x).le _) (wave_nonneg n x),
    (integral_mono (integrable_mix_of_wave hi d) hi fun x =>
      mul_le_of_le_one_left (wave_nonneg n x) (pow_le_one₀ (invMass_pos x).le (invMass_le_one x))).trans
        (hb g p hp)⟩

theorem compact_grid : IsCompact (closure rawGrid) := by
  choose B _hB hB using mixed_bound
  have hc : IsCompact {m : Grid | ∀ d n, m d n ∈ Set.Icc 0 (B n)} :=
    isCompact_pi_infinite (s := fun _ : ℕ => {u : ℕ → ℝ | ∀ n, u n ∈ Set.Icc 0 (B n)})
      fun _ => isCompact_pi_infinite (s := fun n => Set.Icc (0:ℝ) (B n)) fun _ => isCompact_Icc
  refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)
  rintro _ ⟨g,p,hp,rfl⟩ d n
  exact hB n g p hp d

/-- Transfer one closed condition through this compactification. -/
theorem grid_closed {m : Grid} (hm : m ∈ closure rawGrid) {P : Grid → Prop}
    (hc : IsClosed {u | P u})
    (h : ∀ (g : Coefficients) (p : Measure SpectralPoint), Feasible g p → P (mixed p)) :
    P m := by
  refine closure_minimal (s := rawGrid) ?_ hc hm
  rintro _ ⟨g,p,hp,rfl⟩
  exact h g p hp

variable {m : Grid}

theorem grid_defect_nonneg (hm : m ∈ closure rawGrid) : 0 ≤ defect (disp m) := by
  refine grid_closed hm (P := fun a => 0 ≤ defect (disp a))
    (isClosed_le continuous_const (continuous_defect.comp continuous_disp)) ?_
  intro g p hp
  let : IsProbabilityMeasure p := ⟨hp.2.1⟩
  exact defect_integral.nonneg fun _ => sq_nonneg _

theorem grid_marker_nonneg (hm : m ∈ closure rawGrid) : 0 ≤ marker (disp m) := by
  refine grid_closed hm (P := fun a => 0 ≤ marker (disp a))
    (isClosed_le continuous_const (continuous_marker.comp continuous_disp)) ?_
  intro g p hp
  let : IsProbabilityMeasure p := ⟨hp.2.1⟩
  exact marker_integral.nonneg fun _ => sq_nonneg _

theorem grid_symm (hm : m ∈ closure rawGrid) (r n : ℕ) (hr : 2 ≤ r) (hn : 2 ≤ n) :
    disp m r n = disp m n r := by
  refine grid_closed hm (P := fun a => disp a r n = disp a n r)
    (isClosed_eq ((continuous_cell r n).comp continuous_disp)
      ((continuous_cell n r).comp continuous_disp)) ?_
  intro g p hp
  rw [← feasible_disp hp (integrable_wave hp) r n hr,
      ← feasible_disp hp (integrable_wave hp) n r hn, coeffGrid_symm]

theorem grid_nonneg (hm : m ∈ closure rawGrid) (d n : ℕ) : 0 ≤ m d n := by
  refine grid_closed hm (P := fun a => 0 ≤ a d n)
    (isClosed_le continuous_const (continuous_cell d n)) ?_
  exact fun _ _ _ => integral_nonneg fun x =>
    mul_nonneg (pow_nonneg (invMass_pos x).le _) (wave_nonneg _ _)

theorem grid_heavy (hm : m ∈ closure rawGrid) (n : ℕ) :
    0 ≤ 4*m 4 n - 12*m 3 n + 13*m 2 n - 6*m 1 n + m 0 n := by
  refine grid_closed hm (P := fun a =>
    0 ≤ 4*a 4 n - 12*a 3 n + 13*a 2 n - 6*a 1 n + a 0 n)
    (isClosed_le continuous_const (by fun_prop)) ?_
  intro g p hp
  have h := IntegralValue.mix (integrable_wave hp n)
  have he := (((((h 4).mul 4).sub ((h 3).mul 12)).add ((h 2).mul 13)).sub
    ((h 1).mul 6)).add (h 0)
  apply he.nonneg
  intro x
  convert mul_nonneg (sq_nonneg ((invMass x - 1)*(2*invMass x - 1))) (wave_nonneg n x)
    using 1
  ring

theorem grid_wave_one (hm : m ∈ closure rawGrid) (d : ℕ) :
    6*m (d+1) 0 ≤ m d 1 := by
  refine grid_closed hm (P := fun a => 6*a (d+1) 0 ≤ a d 1)
    (isClosed_le (by fun_prop) (continuous_cell d 1)) ?_
  intro g p hp
  unfold mixed
  rw [← integral_const_mul]
  refine integral_mono ((integrable_mix_of_wave (integrable_wave hp 0) (d+1)).const_mul _)
    (integrable_mix_of_wave (integrable_wave hp 1) d) fun x => ?_
  rw [wave_zero, mul_one, pow_succ, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (wave_one_lower x) (pow_nonneg (invMass_pos x).le _)

theorem grid_wave_two (hm : m ∈ closure rawGrid) (d : ℕ) :
    m (d+1) 1 ≤ m d 2 := by
  refine grid_closed hm (P := fun a => a (d+1) 1 ≤ a d 2)
    (isClosed_le (continuous_cell _ _) (continuous_cell _ _)) ?_
  intro g p hp
  refine integral_mono (integrable_mix_of_wave (integrable_wave hp 1) (d+1))
    (integrable_mix_of_wave (integrable_wave hp 2) d) fun x => ?_
  rw [pow_succ, mul_assoc]
  exact mul_le_mul_of_nonneg_left (wave_two_lower x) (pow_nonneg (invMass_pos x).le _)

/-- A signed cubic shift. Unlike the forward square this acts on every column. -/
def difference (m : Grid) (d n : ℕ) : ℝ :=
  6 * m (d+3) n - 11 * m (d+2) n + 6 * m (d+1) n - m d n

private theorem cubic_sq_le (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ 1) (d : ℕ) :
    (z^d * ((z-1)*(2*z-1)*(3*z-1)))^2 ≤ vanish z := by
  have ht : 1 ≤ (z+1)*(2*z+1)*(3*z+1) :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)) (by linarith)
  have hp : (z^d)^2 ≤ ((z+1)*(2*z+1)*(3*z+1))^2 :=
    pow_le_pow_left₀ (pow_nonneg hz d) ((pow_le_one₀ hz hu).trans ht) 2
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right hp (sq_nonneg _)).trans_eq (by unfold vanish; ring)

/-- Young's inequality with a free real parameter. At defect zero that parameter
can be taken with either sign and arbitrarily large magnitude. -/
private theorem raw_difference_bound {g : Coefficients} {p : Measure SpectralPoint}
    (h : Feasible g p) (d n : ℕ) (t : ℝ) :
    2*t*difference (mixed p) d n ≤
      (∫ x, (wave n x)^2 ∂p) + t^2 * defect (disp (mixed p)) := by
  let : IsProbabilityMeasure p := ⟨h.2.1⟩
  have v := IntegralValue.mix (integrable_wave h n)
  have w := (((((v (d+3)).mul 6).sub ((v (d+2)).mul 11)).add
    ((v (d+1)).mul 6)).sub (v d)).mul (2*t)
  have a : IntegralValue p (fun x => (wave n x)^2) (∫ x, (wave n x)^2 ∂p) :=
    ⟨integrable_wave_sq h n, rfl⟩
  have b := a.add (defect_integral.mul (t^2))
  unfold difference
  rw [w.2, b.2]
  refine integral_mono w.1 b.1 fun x => ?_
  have hs := mul_le_mul_of_nonneg_left
    (cubic_sq_le _ (invMass_pos x).le (invMass_le_one x) d) (sq_nonneg t)
  let u := invMass x ^ d * ((invMass x-1)*(2*invMass x-1)*(3*invMass x-1))
  have he := sq_nonneg (wave n x - t * u)
  dsimp only [u] at he
  simp only [pow_add]
  linear_combination hs + he

private theorem closed_difference (d n : ℕ) (B t : ℝ) :
    IsClosed {a : Grid | 2*t*difference a d n ≤ B + t^2 * defect (disp a)} := by
  have hc : Continuous (fun a : Grid => difference a d n) := by
    unfold difference
    fun_prop
  have hd : Continuous (fun a : Grid => defect (disp a)) := continuous_defect.comp continuous_disp
  have h₁ := (continuous_const (y := 2*t)).mul hc
  have h₂ := (continuous_const (y := B)).add ((continuous_const (y := t^2)).mul hd)
  exact isClosed_le h₁ h₂

theorem grid_recur (hm : m ∈ closure rawGrid) (h0 : defect (disp m) = 0) :
    Recur m := by
  intro d n
  obtain ⟨B, _, hb⟩ := wave_sq_bound n
  have h (t : ℝ) : 2*t*difference m d n ≤ B := by
    have hl : 2*t*difference m d n ≤ B + t^2 * defect (disp m) := by
      refine grid_closed hm (P := fun a =>
        2*t*difference a d n ≤ B + t^2 * defect (disp a))
        (closed_difference d n B t) ?_
      intro g p hp
      exact (raw_difference_bound hp d n t).trans (add_le_add (hb g p hp) le_rfl)
    rw [h0, mul_zero, add_zero] at hl
    exact hl
  change difference m d n = 0
  by_contra hne
  have hs := h ((B+1)/(2*difference m d n))
  rw [show 2*((B+1)/(2*difference m d n))*difference m d n = B+1 by field_simp] at hs
  linarith

theorem grid_far_test (hm : m ∈ closure rawGrid) (h0 : defect (disp m) = 0)
    (hf : ∀ d n, 3 ≤ n → m (d+1) n ≤ (2/3:ℝ)*m d n) : 0 ≤ test (disp m) :=
  test_nonneg_of_interpolation (grid_recur hm h0) (grid_symm hm)
    (grid_nonneg hm) (grid_heavy hm) (grid_wave_one hm) (grid_wave_two hm) hf

end ScalarHull
