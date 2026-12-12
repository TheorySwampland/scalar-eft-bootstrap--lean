import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A triangular limit with a boundary layer

For j ≤ K/2 we use Tannery's theorem with a common summable majorant.
For j > K/2 we allow a correction with bounded row average. Decay of the
residue and linear growth of the mass make the second contribution vanish.
-/

noncomputable section

open Filter Finset
open scoped Topology

namespace ScalarHull

/-- The upper half of the row needs only a bound on the average correction. -/
private theorem upper_triangle_bound {r y : ℕ → ℝ} {e f : ℕ → ℕ → ℝ} {A B C : ℝ}
    (hr : ∀ j, 0 ≤ r j) (hrm : Antitone r) (hy : ∀ j, 1 ≤ y j) (hA : 0 ≤ A)
    (hyA : ∀ j : ℕ, (j : ℝ) ≤ A * y j) (he : ∀ K j, 0 ≤ e K j)
    (heS : ∀ K, (∑ j ∈ range (K+1), e K j) ≤ B * (K+1 : ℝ))
    (hC : 0 < C) (hf : ∀ K j, j ≤ K → |f K j| ≤ C * (r j / y j) * e K j)
    (K : ℕ) :
    ‖∑ j ∈ range (K+1), (f K j - if 2*j ≤ K then f K j else 0)‖ ≤
      C * (r (K/2) * (2*A)) * B := by
  let D := C * (r (K/2) * (2*A) / (K+1 : ℝ))
  have hD : 0 ≤ D := by
    have h := hr (K/2)
    unfold D
    positivity
  calc
    _ ≤ ∑ j ∈ range (K+1), D * e K j := by
      apply norm_sum_le_of_le
      intro j hj
      rw [Real.norm_eq_abs]
      by_cases h : 2*j ≤ K
      · rw [ite_eq_left h, sub_self, abs_zero]
        exact mul_nonneg hD (he K j)
      · rw [ite_eq_right h, sub_zero]
        refine (hf K j (Nat.le_of_lt_succ (mem_range.mp hj))).trans ?_
        apply mul_le_mul_of_nonneg_right _ (he K j)
        apply mul_le_mul_of_nonneg_left _ hC.le
        rw [div_le_div_iff₀ (zero_lt_one.trans_le (hy j)) (by positivity)]
        have hK : (K+1 : ℝ) ≤ 2 * A * y j := by
          calc
            _ ≤ 2 * (j : ℝ) := by exact_mod_cast (show K+1 ≤ 2*j by omega)
            _ ≤ 2 * (A * y j) := mul_le_mul_of_nonneg_left (hyA j) (by norm_num)
            _ = _ := (mul_assoc ..).symm
        rw [mul_assoc (r (K/2))]
        exact mul_le_mul (hrm (by omega)) hK (by positivity) (hr _)
    _ = D * ∑ j ∈ range (K+1), e K j := (mul_sum ..).symm
    _ ≤ D * (B * (K+1 : ℝ)) := mul_le_mul_of_nonneg_left (heS K) hD
    _ = _ := by
      unfold D
      have hd : (K+1 : ℝ) ≠ 0 := by positivity
      field_simp

/-- Pointwise convergence gives convergence of the row sums. The bound on e
is uniform on the lower half, and only its mean is bounded on the entire row. -/
theorem triangle_limit {r y : ℕ → ℝ} {e f : ℕ → ℕ → ℝ} {g : ℕ → ℝ} {A B C : ℝ}
    (hr : ∀ j, 0 ≤ r j) (hrm : Antitone r) (hrt : Tendsto r atTop (𝓝 0))
    (hy : ∀ j, 1 ≤ y j) (hA : 0 ≤ A) (hyA : ∀ j : ℕ, (j : ℝ) ≤ A * y j)
    (hs : Summable (fun j => r j / y j)) (he : ∀ K j, 0 ≤ e K j) (hB : 0 < B)
    (heB : ∀ K j, 2*j ≤ K → e K j ≤ B)
    (heS : ∀ K, (∑ j ∈ range (K+1), e K j) ≤ B * (K+1 : ℝ))
    (ht : ∀ j, Tendsto (fun K => f K j) atTop (𝓝 (g j)))
    (hC : 0 < C) (hf : ∀ K j, j ≤ K → |f K j| ≤ C * (r j / y j) * e K j) :
    Summable g ∧ Tendsto (fun K => ∑ j ∈ range (K+1), f K j) atTop (𝓝 (∑' j, g j)) := by
  let low (K j : ℕ) := if 2*j ≤ K then f K j else 0
  have hs' : Summable (fun j => C * (r j / y j) * B) := (hs.mul_left C).mul_right B
  have hl (j : ℕ) : Tendsto (fun K => low K j) atTop (𝓝 (g j)) := by
    apply (ht j).congr'
    filter_upwards [eventually_ge_atTop (2*j)] with K hK
    exact (ite_eq_left hK).symm
  have hb (K j : ℕ) : ‖low K j‖ ≤ C * (r j / y j) * B := by
    have hv := mul_nonneg hC.le (div_nonneg (hr j) (zero_le_one.trans (hy j)))
    unfold low
    split
    · next h =>
      rw [Real.norm_eq_abs]
      exact (hf K j (by omega)).trans (mul_le_mul_of_nonneg_left (heB K j h) hv)
    · rw [norm_zero]
      exact mul_nonneg hv hB.le
  refine ⟨hs'.of_norm_bounded (fun j =>
    le_of_tendsto (hl j).norm (Eventually.of_forall fun K => hb K j)), ?_⟩
  have hlow : Tendsto (fun K => ∑' j, low K j) atTop (𝓝 (∑' j, g j)) :=
    tendsto_tsum_of_dominated_convergence hs' hl (Eventually.of_forall hb)
  have hh : Tendsto (fun K : ℕ => K / 2) atTop atTop := by
    refine tendsto_atTop.2 fun j => ?_
    filter_upwards [eventually_ge_atTop (2*j)] with K hK
    omega
  have hh' : Tendsto (fun K => C * (r (K/2) * (2*A)) * B) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (((hrt.comp hh).mul_const (2*A)).const_mul C).mul_const B
  have hhigh : Tendsto (fun K => (∑ j ∈ range (K+1), f K j) - ∑' j, low K j)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun K => ?_) hh'
    rw [tsum_eq_sum (s := range (K+1)) (f := low K) (fun j hj => ?_), ← sum_sub_distrib]
    · exact upper_triangle_bound hr hrm hy hA hyA he heS hC hf K
    · rw [mem_range] at hj
      exact ite_eq_right (by omega)
  simpa only [sub_add_cancel, zero_add] using hhigh.add hlow

end ScalarHull
