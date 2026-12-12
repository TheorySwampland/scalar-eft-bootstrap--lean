import ScalarHull.StringWeightDef
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Coefficientwise control of the positive crossing correction

The two geometric series in each factor of E have opposite slopes. Partial
fractions imply that the product has nonnegative coefficients. Its value at
one half then bounds the coefficients at every order. For a fixed mass level,
both that value and the constant coefficient tend to one, forcing all other
coefficients to vanish in the limit.
-/

noncomputable section
open Filter Finset PowerSeries
open scoped Topology

namespace ScalarHull.VS

/-- Evaluation at one half as an absolutely summable series of coefficients. -/
def SumHalf (f : PowerSeries ℝ) (s : ℝ) : Prop :=
  HasSum (fun n => coeff n f * (1/2 : ℝ)^n) s

theorem SumHalf.mul {f g : PowerSeries ℝ} {s t : ℝ} (hf : SumHalf f s) (hg : SumHalf g t) :
    SumHalf (f*g) (s*t) := by
  unfold SumHalf at *
  have h := hasSum_sum_range_mul_of_summable_norm
    (f := fun n => coeff n f * (1/2 : ℝ)^n) (g := fun n => coeff n g * (1/2 : ℝ)^n)
    (by simpa only [Real.norm_eq_abs] using hf.summable.abs)
    (by simpa only [Real.norm_eq_abs] using hg.summable.abs)
  rw [hf.tsum_eq, hg.tsum_eq] at h
  convert h using 1
  funext n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hp := pow_add (1/2 : ℝ) i (n-i)
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))] at hp
  dsimp only
  rw [hp]
  ring

theorem sumHalf_geomLine {k a : ℝ} (ha : 0 < a) (hk : |k| < 2*a) :
    SumHalf (geomLine k a⁻¹) (a - k/2)⁻¹ := by
  have hratio : ‖k * a⁻¹ * (1/2 : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr ha),
      abs_of_pos (show (0 : ℝ) < 1/2 by norm_num),
      show |k| * a⁻¹ * (1/2 : ℝ) = |k|/(2*a) by ring]
    exact (div_lt_one (by positivity)).mpr hk
  unfold SumHalf
  convert (hasSum_geometric_of_norm_lt_one hratio).mul_left a⁻¹ using 1
  · funext n
    rw [coeff_geomLine, pow_succ, mul_pow, mul_pow]
    ring
  · rw [← mul_inv, show a * (1 - k * a⁻¹ * (1/2 : ℝ)) = a - k/2 by field_simp]

/-- Opposite slopes with ordered poles give nonnegative product coefficients. -/
theorem coeff_geomLine_pair_nonneg {ℓ a b : ℝ} (hl : 0 < ℓ) (ha : 0 < a) (hab : a ≤ b)
    (n : ℕ) : 0 ≤ coeff n (geomLine ℓ a⁻¹ * geomLine (-ℓ) b⁻¹) := by
  have hb := ha.trans_le hab
  have hu := geomLine_spec ℓ (mul_inv_cancel₀ ha.ne')
  have hv : (C b + C ℓ * X) * geomLine (-ℓ) b⁻¹ = 1 := by
    simpa only [map_neg, neg_mul, sub_neg_eq_add] using geomLine_spec (-ℓ) (mul_inv_cancel₀ hb.ne')
  have hp : C (a+b) * (geomLine ℓ a⁻¹ * geomLine (-ℓ) b⁻¹) =
      geomLine ℓ a⁻¹ + geomLine (-ℓ) b⁻¹ := by
    rw [map_add]
    linear_combination geomLine (-ℓ) b⁻¹ * hu + geomLine ℓ a⁻¹ * hv
  apply nonneg_of_mul_nonneg_right _ (add_pos ha hb)
  rw [← coeff_C_mul, hp, map_add, coeff_geomLine, coeff_geomLine]
  have hneg : -((-ℓ)^n * b⁻¹^(n+1)) ≤ ℓ^n * a⁻¹^(n+1) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, abs_pow, abs_neg, abs_of_pos hl, abs_of_pos (by positivity : 0 < b⁻¹^(n+1))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_pos.mpr hb).le
      ((inv_le_inv₀ hb ha).mpr hab) _) (by positivity)
  linarith only [hneg]

/-- A nonnegative coefficient family with a known evaluation at one half. -/
structure PositiveHalf (f : PowerSeries ℝ) (s : ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ coeff n f
  eval : SumHalf f s

namespace PositiveHalf

variable {f g : PowerSeries ℝ} {s t : ℝ}

theorem const {a : ℝ} (ha : 0 ≤ a) : PositiveHalf (C a) a := by
  constructor
  · intro n
    rw [coeff_C]
    split <;> simp [ha]
  · unfold SumHalf
    convert hasSum_ite_eq (0:ℕ) a using 1
    funext n
    by_cases hn : n = 0 <;> simp [coeff_C, hn]

theorem mul (hf : PositiveHalf f s) (hg : PositiveHalf g t) : PositiveHalf (f*g) (s*t) := by
  refine ⟨fun n => ?_, hf.eval.mul hg.eval⟩
  rw [coeff_mul]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hf.nonneg i.1) (hg.nonneg i.2)

theorem prod {ι : Type*} (u : Finset ι) {F : ι → PowerSeries ℝ} {v : ι → ℝ}
    (h : ∀ i ∈ u, PositiveHalf (F i) (v i)) :
    PositiveHalf (∏ i ∈ u, F i) (∏ i ∈ u, v i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using const (a := 1) zero_le_one
  | @insert i u hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (h i (mem_insert_self i u)).mul (ih fun k hk => h k (mem_insert_of_mem hk))

theorem coeff_le (hf : PositiveHalf f s) (n : ℕ) : |coeff n f| ≤ 2^n * s := by
  have hp : coeff n f * (1/2 : ℝ)^n ≤ s :=
    le_hasSum hf.eval n fun k _ => mul_nonneg (hf.nonneg k) (by positivity)
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm s] at hp
  rw [abs_of_nonneg (hf.nonneg n)]
  exact hp

theorem coeff_le_sub (hf : PositiveHalf f s) {n : ℕ} (hn : n ≠ 0) :
    coeff n f ≤ 2^n * (s - coeff 0 f) := by
  have hp : ∑ k ∈ ({n,0} : Finset ℕ), coeff k f * (1/2 : ℝ)^k ≤ s :=
    sum_le_hasSum _ (fun k _ => mul_nonneg (hf.nonneg k) (by positivity)) hf.eval
  rwa [Finset.sum_pair hn, pow_zero, mul_one, ← le_sub_iff_add_le, one_div, inv_pow,
    ← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm (s - coeff 0 f)] at hp

end PositiveHalf

/-- Every factor is evaluated within its convergence interval. -/
theorem positiveHalf_E {ℓ : ℝ} (hl : 0 < ℓ) (K j : ℕ) :
    PositiveHalf (E ℓ K j) (corr ℓ K j) := by
  have hz : 0 ≤ Z ℓ K j := by
    unfold Z
    have hp : 0 < ∏ i ∈ range j, (3*ℓ+K+i) := prod_pos fun _ _ => by positivity
    positivity
  unfold E corr
  refine (PositiveHalf.const hz).mul (PositiveHalf.prod _ fun i _ => ?_)
  have ha : 0 < ℓ + (K-i : ℕ) := by positivity
  have hb : 0 < 2*ℓ + K + i := by positivity
  have hki : ((K-i : ℕ) : ℝ) ≤ K := Nat.cast_le.mpr (Nat.sub_le _ _)
  have hi : 0 ≤ (i : ℝ) := by positivity
  refine ⟨coeff_geomLine_pair_nonneg hl ha (by linarith), ?_⟩
  have hu := sumHalf_geomLine (k := ℓ) ha (by
    rw [abs_of_pos hl]
    linarith [Nat.cast_nonneg (α := ℝ) (K-i)])
  have hv := sumHalf_geomLine (k := -ℓ) hb (by
    rw [abs_neg, abs_of_pos hl]
    linarith [Nat.cast_nonneg (α := ℝ) K])
  convert hu.mul hv using 1
  ring

/-- The bound required for convergence at each fixed angular order. -/
theorem coeff_E_bound {ℓ : ℝ} (hl : 0 < ℓ) (K j n : ℕ) (_hj : j ≤ K) :
    |coeff n (E ℓ K j)| ≤ 2^n * corr ℓ K j :=
  (positiveHalf_E hl K j).coeff_le n

/-- The numerator and denominator both contribute two factors at each level.
The offsets a,b specialize to the evaluations at zero and at one half. -/
private def normalized (ℓ a b : ℝ) (K j : ℕ) : ℝ :=
  Z ℓ K j * ∏ i ∈ range (j+1), ((a+(K-i : ℕ))⁻¹ * (b+K+i)⁻¹)

private theorem normalized_succ (ℓ a b : ℝ) (K j : ℕ) :
    normalized ℓ a b K (j+1) = normalized ℓ a b K j *
      ((K-j : ℕ) / (a + (K-(j+1) : ℕ))) * ((3*ℓ+K+j) / (b+K+(j+1 : ℕ))) := by
  unfold normalized Z
  rw [Nat.descFactorial_succ, Nat.cast_mul, prod_range_succ _ j, prod_range_succ _ (j+1)]
  simp only [div_eq_mul_inv]
  ring

private theorem tendsto_shift_div_shift (a b : ℝ) :
    Tendsto (fun k : ℕ => (a+k) / (b+k)) atTop (𝓝 1) := by
  simpa only [one_mul, div_one] using
    tendsto_add_mul_div_add_mul_atTop_nhds a b 1 (one_ne_zero : (1:ℝ) ≠ 0)

private theorem normalized_tendsto (ℓ a b : ℝ) (j : ℕ) :
    Tendsto (fun K => normalized ℓ a b K j) atTop (𝓝 1) := by
  induction j with
  | zero =>
    have h := (tendsto_shift_div_shift 1 a).mul (tendsto_shift_div_shift 1 b)
    rw [one_mul] at h
    refine h.congr' (Eventually.of_forall fun K => ?_)
    simp [normalized, Z, div_eq_mul_inv]
    ring
  | succ j ih =>
    have h := (ih.mul (tendsto_shift_div_shift (-(j:ℝ)) (a - (j+1)))).mul
      (tendsto_shift_div_shift (3*ℓ+j) (b+(j+1)))
    simp only [one_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (j+1)] with K hK
    rw [normalized_succ]
    push_cast [Nat.cast_sub hK, Nat.cast_sub (show j ≤ K by omega)]
    ring

private theorem coeff_zero_E (ℓ : ℝ) (K j : ℕ) :
    coeff 0 (E ℓ K j) = normalized ℓ ℓ (2*ℓ) K j := by
  have h (k b : ℝ) : constantCoeff (geomLine k b) = b := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_geomLine]
    simp
  simp only [E, normalized, coeff_zero_eq_constantCoeff_apply, map_mul, map_prod,
    constantCoeff_C, h]

/-- For any fixed level, the two evaluations have the same unit limit. -/
theorem coeff_E_tendsto {ℓ : ℝ} (hl : 0 < ℓ) (j n : ℕ) :
    Tendsto (fun K => coeff n (E ℓ K j)) atTop (𝓝 (if n=0 then (1:ℝ) else 0)) := by
  have hzero : Tendsto (fun K => coeff 0 (E ℓ K j)) atTop (𝓝 1) := by
    simp only [coeff_zero_E]
    exact normalized_tendsto _ _ _ _
  by_cases hn : n = 0
  · simpa [hn] using hzero
  rw [ite_eq_right hn]
  have hhalf : Tendsto (fun K => corr ℓ K j) atTop (𝓝 1) :=
    normalized_tendsto ℓ (ℓ/2) (5*ℓ/2) j
  have hdiff := (hhalf.sub hzero).const_mul (2^n : ℝ)
  rw [sub_self, mul_zero] at hdiff
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff
    (fun K => (positiveHalf_E hl K j).nonneg n)
    (fun K => (positiveHalf_E hl K j).coeff_le_sub hn)

end ScalarHull.VS
