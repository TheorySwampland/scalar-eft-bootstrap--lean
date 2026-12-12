import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Gram recurrence on a uniform grid

The monic, uniform-weight Hahn polynomials at grid size N have a falling-factorial
expansion. At degree N this expansion reduces to the grid's vanishing polynomial.
The three-term recurrence continues to that last step. See work/string.md.
-/

noncomputable section
open Finset
namespace ScalarHull.Gram

/-- Falling factorial of a real input. -/
def falling (y : ℝ) (j : ℕ) : ℝ := ∏ i ∈ range j, (y - i)

@[simp] theorem falling_zero (y : ℝ) : falling y 0 = 1 := by simp [falling]

theorem falling_succ (y : ℝ) (j : ℕ) :
    falling y (j+1) = falling y j * (y - j) := prod_range_succ _ _

/-- A monic Gram polynomial's coefficients in the falling-factorial basis.
The real grid-size parameter keeps the recurrence polynomial in N. -/
def weight (N : ℝ) (k j : ℕ) : ℝ :=
  if j ≤ k then
    ((Nat.factorial (k+j) : ℝ) * (Nat.factorial k : ℝ)^2 /
      ((Nat.factorial j : ℝ)^2 * (Nat.factorial (k-j) : ℝ) * Nat.factorial (2*k))) *
        ∏ i ∈ Ico j k, ((i : ℝ) + 1 - N)
  else 0

/-- Value at y in the unscaled grid coordinate. -/
def gram (N : ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  ∑ j ∈ range (k+1), weight N k j * falling y j

@[simp] theorem weight_self (N : ℝ) (k : ℕ) : weight N k k = 1 := by
  simp only [weight, le_refl, ite_true, Nat.sub_self, Nat.factorial_zero, Nat.cast_one,
    Ico_self, prod_empty, mul_one, two_mul]
  field_simp

theorem weight_of_gt (N : ℝ) {k j : ℕ} (h : k < j) : weight N k j = 0 := by
  simp [weight, not_le.mpr h]

@[simp] theorem gram_zero (N y : ℝ) : gram N 0 y = 1 := by simp [gram]

theorem gram_one (N y : ℝ) : gram N 1 y = y - (N-1)/2 := by
  norm_num [gram, sum_range_succ, falling_succ, weight, Nat.factorial,
    Nat.Ico_zero_eq_range, prod_range_succ]
  ring

/-- At the grid size the final polynomial vanishes on the entire grid. -/
theorem gram_terminal (n : ℕ) (y : ℝ) : gram n n y = falling y n := by
  rw [gram, sum_range_succ, weight_self, one_mul]
  suffices ∑ j ∈ range n, weight n n j * falling y j = 0 by rw [this, zero_add]
  apply sum_eq_zero
  intro j hj
  have hjn := mem_range.mp hj
  have hp : ∏ i ∈ Ico j n, ((i : ℝ) + 1 - n) = 0 := by
    apply prod_eq_zero (mem_Ico.mpr (show j ≤ n-1 ∧ n-1 < n by omega))
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  rw [weight, ite_eq_left hjn.le, hp, mul_zero, zero_mul]

private def prev (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => a j

private theorem up (N : ℝ) (k j : ℕ) (hj : j ≤ k+1) :
    2 * (2*(k : ℝ)+1) * (k+1-j) * weight N (k+1) j =
      (k+1-N) * (k+1+j) * (k+1) * weight N k j := by
  rcases eq_or_lt_of_le hj with rfl | hj'
  · rw [weight_of_gt N (Nat.lt_succ_self k)]
    push_cast
    ring
  have hjk : j ≤ k := by omega
  rw [weight, weight, ite_eq_left hj, ite_eq_left hjk, prod_Ico_succ_top hjk,
    show k+1+j = k+j+1 by omega, show k+1-j = k-j+1 by omega,
    show 2*(k+1) = 2*k+1+1 by omega]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_sub hjk, Nat.cast_ofNat]
  have hpos : (0 : ℝ) < k - (j : ℝ) + 1 := by
    have : (j : ℝ) ≤ k := by exact_mod_cast hjk
    linarith
  field_simp
  ring

private theorem left (N : ℝ) (k j : ℕ) (hj : j ≤ k+1) :
    ((k : ℝ)+1-j) * (k+j) * prev (weight N k) j =
      (j-N) * (j : ℝ)^2 * weight N k j := by
  cases j with
  | zero => simp [prev]
  | succ j =>
    rw [prev]
    rcases eq_or_lt_of_le hj with heq | hlt
    · have : j = k := by omega
      subst j
      rw [weight_of_gt N (Nat.lt_succ_self k)]
      push_cast
      ring
    have hjk : j < k := by omega
    rw [weight, weight, ite_eq_left hjk.le, ite_eq_left (show j+1 ≤ k by omega), prod_eq_prod_Ico_succ_bot hjk,
      show k-j = k-(j+1)+1 by omega, show k+j.succ = k+j+1 by omega]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_succ,
      Nat.cast_sub (show j+1 ≤ k by omega)]
    have hpos : (0 : ℝ) < k - ((j : ℝ) + 1) + 1 := by
      have : (j : ℝ) < k := by exact_mod_cast hjk
      linarith
    field_simp
    ring

/-- Coefficient of the preceding polynomial in the unscaled monic recurrence. -/
def subdiag (N : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ)^2 * (N^2-k^2) / (4*(4*(k : ℝ)^2-1))

private theorem coefficient_identity (N k j A B C D : ℝ)
    (hk : 1 ≤ k) (hj : 0 ≤ j) (hjk : j ≤ k)
    (hu : 2 * (2*k+1) * (k+1-j) * A = (k+1-N)*(k+1+j)*(k+1)*B)
    (hl : (k+1-j)*(k+j)*C = (j-N)*j^2*B)
    (hd : (k-N)*(k+j)*k*D = 2*(2*k-1)*(k-j)*B) :
    A = C + (j-(N-1)/2)*B - (k^2*(N^2-k^2)/(4*(4*k^2-1)))*D := by
  have hp : 0 < 4*k^2-1 := by nlinarith
  have hp' : 0 < k+1-j := by linarith
  have hp'' : 0 < k+j := by linarith
  have ht : 4*(4*k^2-1) * (k^2*(N^2-k^2)/(4*(4*k^2-1))) = k^2*(N^2-k^2) :=
    mul_div_cancel₀ _ (by positivity)
  apply mul_left_cancel₀ (show 4*(4*k^2-1)*(k+1-j)*(k+j) ≠ 0 by positivity)
  linear_combination 2*(2*k-1)*(k+j) * hu - 4*(4*k^2-1) * hl -
    k*(k+N)*(k+1-j) * hd + (k+1-j)*(k+j)*D * ht

private theorem weight_step (N : ℝ) (k j : ℕ) (hj : j ≤ k+2) :
    weight N (k+2) j = prev (weight N (k+1)) j +
      ((j : ℝ)-(N-1)/2)*weight N (k+1) j - subdiag N (k+1)*weight N k j := by
  rcases eq_or_lt_of_le hj with rfl | hj'
  · rw [prev, weight_self, weight_self, weight_of_gt N (show k+1 < k+2 by omega),
      weight_of_gt N (show k < k+2 by omega)]
    ring
  have hjk : j ≤ k+1 := by omega
  refine coefficient_identity N ((k+1 : ℕ) : ℝ) j _ _ _ _ ?_ (by positivity)
    (by exact_mod_cast hjk) (up N (k+1) j hj) (left N (k+1) j hj) ?_
  · push_cast
    linarith [(Nat.cast_nonneg (α := ℝ) k)]
  · push_cast
    linear_combination -up N k j hjk

private theorem shift_sum (N d y : ℝ) (k : ℕ) :
    ∑ j ∈ range (k+2), (prev (weight N k) j + ((j : ℝ)-d)*weight N k j)*falling y j =
      (y-d)*gram N k y := by
  simp only [add_mul, sum_add_distrib]
  rw [sum_range_succ' _ (k+1), sum_range_succ
    (fun j => ((j : ℝ)-d)*weight N k j * falling y j) (k+1),
    weight_of_gt N (Nat.lt_succ_self k), mul_zero, zero_mul, add_zero]
  simp only [prev, zero_mul, add_zero, gram, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [falling_succ]
  ring

theorem gram_step (N y : ℝ) (k : ℕ) :
    gram N (k+2) y = (y-(N-1)/2)*gram N (k+1) y - subdiag N (k+1)*gram N k y := by
  have hpad : (∑ j ∈ range (k+3), weight N k j * falling y j) = gram N k y := by
    rw [sum_range_succ, sum_range_succ, weight_of_gt N (show k < k+2 by omega),
      weight_of_gt N (show k < k+1 by omega)]
    simp [gram]
  rw [← shift_sum, ← hpad, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [weight_step N k j (by have := mem_range.mp hj; omega)]
  ring


/-! ## Comparing two monic recurrences -/

/-- Backward coefficient for the monic Legendre recurrence. -/
def beta (d : ℕ) : ℝ := (d : ℝ)^2 / (4*(d : ℝ)^2-1)

@[simp] theorem beta_zero : beta 0 = 0 := by simp [beta]

theorem beta_pos {d : ℕ} (hd : 0 < d) : 0 < beta d := by
  have h : (1 : ℝ) ≤ d := by exact_mod_cast hd
  exact div_pos (by positivity) (by nlinarith)

theorem beta_antitone {j k : ℕ} (hj : 0 < j) (hjk : j ≤ k) : beta k ≤ beta j := by
  have h : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h' : (j : ℝ) ≤ k := by exact_mod_cast hjk
  unfold beta
  rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
  nlinarith

/-- The comparison is valid even at zero shift, and does not require k < n. -/
theorem subdiag_le {n : ℕ} {b : ℝ} (hb : 0 ≤ b) {j k : ℕ} (hj : 0 < j) (hjk : j ≤ k) :
    subdiag n k ≤ beta j * (((n : ℝ)+b)/2)^2 := by
  calc
    subdiag n k = beta k * (((n : ℝ)^2 - k^2) / 4) := by
      unfold subdiag beta
      rw [div_mul_div_comm, mul_comm _ (4 : ℝ)]
    _ ≤ beta k * (((n : ℝ)+b)/2)^2 := by
      apply mul_le_mul_of_nonneg_left _ (beta_pos (hj.trans_le hjk)).le
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hb, sq_nonneg (k : ℝ)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (beta_antitone hj hjk) (sq_nonneg _)

/-- Connection coefficients of the monic Gram recurrence in a scaled monic
Legendre family. The latter family has backward coefficient β(d) ρ². -/
def connect (N ρ : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun d => if d = 0 then 1 else 0
  | 1 => fun d => if d = 1 then 1 else 0
  | k+2 => fun d => prev (connect N ρ (k+1)) d +
      (beta (d+1) * ρ^2 * connect N ρ (k+1) (d+1) - subdiag N (k+1) * connect N ρ k d)

theorem connect_support (N ρ : ℝ) (k d : ℕ) (h : k < d ∨ d % 2 ≠ k % 2) :
    connect N ρ k d = 0 := by
  induction k using Nat.twoStepInduction generalizing d with
  | zero => simp [connect, show d ≠ 0 by omega]
  | one => simp [connect, show d ≠ 1 by omega]
  | more k ih ih' =>
    simp only [connect, ih' (d+1) (by omega), ih d (by omega)]
    cases d with
    | zero => simp [prev]
    | succ d => rw [prev, ih' d (by omega)]; ring

/-- Nonnegativity and the adjacent-row bound are proved simultaneously. -/
theorem connect_comparison (n : ℕ) {b : ℝ} (hb : 0 ≤ b) (k : ℕ) :
    let c := connect n (((n : ℝ)+b)/2)
    (∀ d, 0 ≤ c k d) ∧ (∀ d, 0 ≤ c (k+1) d) ∧
      (∀ d, c k d ≤ c (k+1) (d+1)) := by
  dsimp only
  induction k with
  | zero =>
    refine ⟨fun d => ?_, fun d => ?_, fun d => ?_⟩ <;> simp [connect] <;> split <;> norm_num
  | succ k ih =>
    let ρ := ((n : ℝ)+b)/2
    let c := connect n ρ
    have hmove (d : ℕ) : prev (c (k+1)) d ≤ c (k+2) d := by
      change prev (connect n ρ (k+1)) d ≤ connect n ρ (k+2) d
      rw [connect]
      apply le_add_of_nonneg_right
      apply sub_nonneg.mpr
      have hβ : 0 ≤ beta (d+1) * ρ^2 :=
        mul_nonneg (beta_pos (Nat.succ_pos d)).le (sq_nonneg _)
      by_cases hd : d ≤ k
      · exact mul_le_mul (subdiag_le hb (Nat.succ_pos d) (Nat.succ_le_succ hd))
          (ih.2.2 d) (ih.1 d) hβ
      · rw [connect_support n ρ k d (Or.inl (by omega))]
        simpa only [mul_zero] using mul_nonneg hβ (ih.2.1 (d+1))
    refine ⟨ih.2.1, fun d => le_trans ?_ (hmove d), fun d => hmove (d+1)⟩
    cases d with
    | zero => exact le_rfl
    | succ d => exact ih.2.1 d

private theorem move_sum (N ρ x : ℝ) (P : ℕ → ℝ)
    (hP : ∀ d, ρ*x*P d = P (d+1) + beta d * ρ^2 * P (d-1))
    (k : ℕ) :
    (∑ d ∈ range (k+2), (prev (connect N ρ k) d +
      beta (d+1) * ρ^2 * connect N ρ k (d+1)) * P d) =
      ρ*x * ∑ d ∈ range (k+1), connect N ρ k d * P d := by
  have hm : (∑ d ∈ range (k+2), beta (d+1) * ρ^2 * connect N ρ k (d+1) * P d) =
      ∑ d ∈ range (k+1), beta d * ρ^2 * connect N ρ k d * P (d-1) := by
    rw [sum_range_succ, sum_range_succ, sum_range_succ'
      (fun d => beta d * ρ^2 * connect N ρ k d * P (d-1)) k]
    simp [connect_support N ρ k (k+2) (Or.inl (by omega)),
      connect_support N ρ k (k+1) (Or.inl (by omega))]
  simp only [add_mul, sum_add_distrib]
  rw [hm, sum_range_succ' _ (k+1)]
  simp only [prev, zero_mul, add_zero, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  linear_combination -connect N ρ k d * hP d

/-- Expansion against any sequence with the scaled monic Legendre recurrence.
This is a finite identity with no orthogonality or convergence assumptions. -/
theorem gram_expand (N ρ x : ℝ) (P : ℕ → ℝ) (h₀ : P 0 = 1)
    (hP : ∀ d, ρ*x*P d = P (d+1) + beta d * ρ^2 * P (d-1))
    (k : ℕ) :
    gram N k (ρ*x+(N-1)/2) = ∑ d ∈ range (k+1), connect N ρ k d * P d := by
  induction k using Nat.twoStepInduction with
  | zero => simp [connect, h₀]
  | one => simpa [connect, gram_one, sum_range_succ, h₀] using hP 0
  | more k ih ih' =>
    have hpad : (∑ d ∈ range (k+3), connect N ρ k d * P d) =
        ∑ d ∈ range (k+1), connect N ρ k d * P d := by
      rw [sum_range_succ, sum_range_succ]
      simp [connect_support N ρ k (k+2) (Or.inl (by omega)),
        connect_support N ρ k (k+1) (Or.inl (by omega))]
    rw [gram_step, add_sub_cancel_right, ih, ih', ← move_sum N ρ x P hP (k+1),
      ← hpad, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    simp only [connect]
    ring

/-! ## Passage from monic to ordinary Legendre normalization -/

/-- Multiplier taking the standard Legendre basis to the scaled monic basis. -/
def scale (ρ : ℝ) : ℕ → ℝ
  | 0 => 1
  | d+1 => scale ρ d * ρ * ((d : ℝ)+1) / (2*d+1)

theorem scale_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (d : ℕ) : 0 ≤ scale ρ d := by
  induction d with
  | zero => simp [scale]
  | succ d ih => rw [scale]; positivity

theorem scale_recurrence (ρ x : ℝ) (P : ℕ → ℝ) (h₀ : P 0 = 1) (h₁ : P 1 = x)
    (hr : ∀ j : ℕ, ((j : ℝ)+2)*P (j+2) = (2*j+3)*x*P (j+1) - (j+1)*P j)
    (d : ℕ) :
    ρ*x*(scale ρ d * P d) = scale ρ (d+1) * P (d+1) +
      beta d * ρ^2 * (scale ρ (d-1) * P (d-1)) := by
  cases d with
  | zero => simp [h₀, h₁, scale]
  | succ j =>
    have h : x*P (j+1) = (((j : ℝ)+2)*P (j+2) + (j+1)*P j) / (2*j+3) := by
      apply (eq_div_iff (by positivity : 2*(j : ℝ)+3 ≠ 0)).mpr
      linear_combination -hr j
    calc
      _ = ρ * scale ρ (j+1) * (x * P (j+1)) := by ring
      _ = _ := by
        rw [h]
        simp only [Nat.add_sub_cancel, scale, beta, Nat.cast_add, Nat.cast_one]
        rw [show 4 * ((j : ℝ)+1)^2-1 = (2*j+1)*(2*j+3) by ring,
          show 2 * ((j : ℝ)+1)+1 = 2*j+3 by ring]
        field_simp
        ring

/-- Numerator of the square root at level n in the angular coordinate. -/
def angularRoot (n : ℕ) (b x : ℝ) : ℝ :=
  ∏ i ∈ range n, (((1-(n : ℝ)+(n+b)*x)/2) + i)

theorem angularRoot_eq (n : ℕ) (b x : ℝ) :
    angularRoot n b x = gram n n ((((n : ℝ)+b)/2)*x+(n-1)/2) := by
  rw [gram_terminal, falling, ← prod_range_reflect]
  refine prod_congr rfl fun i hi => ?_
  have hin := mem_range.mp hi
  rw [Nat.cast_sub (show i ≤ n-1 by omega),
    Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  ring

/-- Explicit nonnegative Legendre coefficients of the uniform-grid product. -/
def angularCoeff (n : ℕ) (b : ℝ) (d : ℕ) : ℝ :=
  connect n (((n : ℝ)+b)/2) n d * scale (((n : ℝ)+b)/2) d

theorem angularCoeff_nonneg (n : ℕ) {b : ℝ} (hb : 0 ≤ b) (d : ℕ) :
    0 ≤ angularCoeff n b d :=
  mul_nonneg ((connect_comparison n hb n).1 d) (scale_nonneg (by positivity) d)

theorem angularCoeff_support (n : ℕ) (b : ℝ) (d : ℕ) (h : n < d ∨ d % 2 ≠ n % 2) :
    angularCoeff n b d = 0 := by
  rw [angularCoeff, connect_support _ _ _ _ h, zero_mul]

/-- The expansion theorem formulated for any sequence satisfying Bonnet's
recurrence, specialized to the project's actual Legendre polynomials downstream. -/
theorem angularRoot_expand (n : ℕ) (b x : ℝ) (P : ℕ → ℝ) (h₀ : P 0 = 1) (h₁ : P 1 = x)
    (hr : ∀ j : ℕ, ((j : ℝ)+2)*P (j+2) = (2*j+3)*x*P (j+1) - (j+1)*P j) :
    angularRoot n b x = ∑ d ∈ range (n+1), angularCoeff n b d * P d := by
  let ρ := ((n : ℝ)+b)/2
  rw [angularRoot_eq, gram_expand (n : ℝ) ρ x (fun d => scale ρ d * P d)
    (by simp [scale, h₀]) (scale_recurrence ρ x P h₀ h₁ hr)]
  exact sum_congr rfl fun d _ => (mul_assoc _ _ _).symm

end ScalarHull.Gram
