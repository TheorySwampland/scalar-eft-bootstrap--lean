import ScalarHull.Face
import Mathlib.Algebra.LinearRecurrence
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-!
# Exact interpolation on the three-mass face

A mixed moment grid on the zero set of (z-1)(2z-1)(3z-1) satisfies a
recurrence in the exponent of z. Here z is the reciprocal mass squared.
Solving the recurrence separates the three angular rows, without passing
to a limit of spectral measures. Squared Lagrange polynomials retain
positivity on raw measures before taking closures.
-/

noncomputable section

open Filter Topology

namespace ScalarHull

/-- The mixed-moment recurrence for squared masses 1, 2, 3. -/
def Recur (m : Grid) : Prop :=
  ∀ d n, 6 * m (d+3) n - 11 * m (d+2) n + 6 * m (d+1) n - m d n = 0

/-- Lagrange projection to the reciprocal mass 1. -/
def light (m : Grid) (n : ℕ) : ℝ :=
  (6 * m 2 n - 5 * m 1 n + m 0 n) / 2

/-- Lagrange projection to the reciprocal mass 1/2. -/
def middle (m : Grid) (n : ℕ) : ℝ :=
  -12 * m 2 n + 16 * m 1 n - 4 * m 0 n

/-- Lagrange projection to the reciprocal mass 1/3. -/
def heavy (m : Grid) (n : ℕ) : ℝ :=
  9/2 * (2 * m 2 n - 3 * m 1 n + m 0 n)

private def faceRec : LinearRecurrence ℝ where
  order := 3
  coeffs := ![1/6, -1, 11/6]

private lemma faceRec_solution (u : ℕ → ℝ) :
    faceRec.IsSolution u ↔
      ∀ d, 6 * u (d+3) - 11 * u (d+2) + 6 * u (d+1) - u d = 0 := by
  unfold LinearRecurrence.IsSolution faceRec
  apply forall_congr'
  intro d
  norm_num [Fin.sum_univ_succ]
  constructor <;> intro h <;> linarith

variable {m : Grid}

/-- The three angular rows determine every mixed moment on the face. -/
theorem interpolate (hm : Recur m) (d n : ℕ) :
    m d n = 1^d * light m n + (1/2:ℝ)^d * middle m n + (1/3:ℝ)^d * heavy m n := by
  let u : ℕ → ℝ := fun k => m k n
  let v : ℕ → ℝ := fun k =>
    1^k * light m n + (1/2:ℝ)^k * middle m n + (1/3:ℝ)^k * heavy m n
  have hu : faceRec.IsSolution u :=
    (faceRec_solution u).mpr fun k => hm k n
  have hv : faceRec.IsSolution v := by
    apply (faceRec_solution v).mpr
    intro k
    simp only [v, pow_add, one_pow]
    ring
  suffices h : u = v from congrFun h d
  apply (faceRec.eq_iff_eqOn_range_order u v hu hv).mpr
  intro k hk
  have hk3 : k < 3 := Finset.mem_range.mp hk
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
    dsimp [u, v, light, middle, heavy] <;> ring

private lemma disp_add_grid (a b : Grid) (r n : ℕ) :
    disp (a+b) r n = disp a r n + disp b r n := by
  simp only [disp, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

private lemma disp_mode (z : ℝ) (h : ℕ → ℝ) (r n : ℕ) :
    disp (fun d k => z^d * h k) r n = pole z h r n := by
  unfold disp pole
  rw [mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  simp only [pow_add]
  ring

/-- Dispersion on the face agrees with the three-pole formula at all orders. -/
theorem disp_interpolate (hm : Recur m) (r n : ℕ) :
    disp m r n = pole 1 (light m) r n + pole (1/2) (middle m) r n +
      pole (1/3) (heavy m) r n := by
  have hs : m = (fun d k => (1:ℝ)^d * light m k) +
      (fun d k => (1/2:ℝ)^d * middle m k) + (fun d k => (1/3:ℝ)^d * heavy m k) :=
    funext fun d => funext fun k => interpolate hm d k
  exact (congrArg (fun g => disp g r n) hs).trans (by
    rw [disp_add_grid, disp_add_grid, disp_mode, disp_mode, disp_mode])

/-- Large reciprocal-mass exponents select the lightest row. -/
theorem tendsto_light (hm : Recur m) (n : ℕ) :
    Tendsto (fun d => m d n) atTop (𝓝 (light m n)) := by
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ))
    (by norm_num) (by norm_num)
  have h3 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/3:ℝ))
    (by norm_num) (by norm_num)
  simp_rw [interpolate hm, one_pow, one_mul]
  simpa using ((h2.mul_const (middle m n)).const_add (light m n)).add
    (h3.mul_const (heavy m n))

/-- The square of the heavy-node Lagrange polynomial represents the same row. -/
theorem heavy_eq (hm : Recur m) (n : ℕ) :
    heavy m n = (81/4:ℝ) * (4*m 4 n - 12*m 3 n + 13*m 2 n - 6*m 1 n + m 0 n) := by
  rw [interpolate hm 4, interpolate hm 3, interpolate hm 2, interpolate hm 1,
    interpolate hm 0]
  ring

/-- The light row can already be read from even exponents. -/
theorem light_even_eq (hm : Recur m) (n : ℕ) :
    light m n = (36*m 4 n - 13*m 2 n + m 0 n) / 24 := by
  rw [interpolate hm 4, interpolate hm 2, interpolate hm 0]
  ring

/-- At n = 0 all terms on the right are obtained from forward coefficients.
The polynomial is the square of (36 z⁴ - 13 z² + 1) / 24. -/
theorem light_even_sq_eq (hm : Recur m) (n : ℕ) :
    light m n = (1296*m 8 n - 936*m 6 n + 241*m 4 n - 26*m 2 n + m 0 n) / 576 := by
  rw [interpolate hm 8, interpolate hm 6, interpolate hm 4, interpolate hm 2,
    interpolate hm 0]
  ring

/-- The sign test ignores the two undetermined subtraction rows. -/
theorem test_congr {a b : Grid} (h : ∀ r n, 2 ≤ r → a r n = b r n) :
    test a = test b := by
  let fill : Grid → Grid := fun g r n => g (r-2+2) n
  have he : fill a = fill b := funext fun r => funext fun n => h _ n (by omega)
  calc
    test a = test (fill a) := by rfl
    _ = test (fill b) := congrArg test he
    _ = test b := by rfl

/-- On the face, the support bound on spins at least four removes the light row.
The inequalities on the first two waves and crossing then give the sign test. -/
theorem test_nonneg_of_interpolation (hm : Recur m)
    (hs : ∀ r n, 2 ≤ r → 2 ≤ n → disp m r n = disp m n r)
    (hn : ∀ d n, 0 ≤ m d n)
    (hh : ∀ n, 0 ≤ 4*m 4 n - 12*m 3 n + 13*m 2 n - 6*m 1 n + m 0 n)
    (h1 : ∀ d, 6*m (d+1) 0 ≤ m d 1)
    (h2 : ∀ d, m (d+1) 1 ≤ m d 2)
    (hf : ∀ d n, 3 ≤ n → m (d+1) n ≤ (2/3:ℝ) * m d n) :
    0 ≤ test (disp m) := by
  have shift (n : ℕ) : Tendsto (fun d => m (d+1) n) atTop (𝓝 (light m n)) :=
    (tendsto_light hm n).comp (tendsto_add_atTop_nat 1)
  have pos (n : ℕ) : 0 ≤ light m n :=
    ge_of_tendsto' (tendsto_light hm n) fun d => hn d n
  have high (n : ℕ) (h : 3 ≤ n) : light m n = 0 := by
    have he : light m n ≤ (2/3:ℝ) * light m n :=
      le_of_tendsto_of_tendsto' (shift n) ((tendsto_light hm n).const_mul (2/3:ℝ))
        fun d => hf d n h
    linarith [pos n]
  have ha : ∀ r n, 2 ≤ r → disp m r n =
      pole 1 (light m) r n + pole (1/2) (middle m) r n + pole (1/3) (heavy m) r n :=
    fun r n _ => disp_interpolate hm r n
  have e2 := light_two_eq_zero ha hs high
  have b2 : light m 1 ≤ light m 2 :=
    le_of_tendsto_of_tendsto' (shift 1) (tendsto_light hm 2) h2
  have b1 : 6 * light m 0 ≤ light m 1 :=
    le_of_tendsto_of_tendsto' ((shift 0).const_mul 6) (tendsto_light hm 1) h1
  apply test_nonneg ha hs
  · intro n
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | rfl | h
    · linarith [pos 0]
    · linarith [pos 1]
    · exact e2
    · exact high n h
  · intro n
    rw [heavy_eq hm]
    exact mul_nonneg (by norm_num) (hh n)

end ScalarHull
