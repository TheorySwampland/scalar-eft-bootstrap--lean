import ScalarHull.StringWeightDef
import Mathlib.Analysis.PSeries

/-!
# Uniform summation estimates at the angular test point

The same telescoping inequality bounds the mean of the correction over all
levels and its supremum over the lower half of the levels. In particular it
works for arbitrarily small positive spacing parameter ℓ. A second telescoping
estimate proves summability without a gamma-function asymptotic.
-/

noncomputable section
open Finset Filter
open scoped Topology

namespace ScalarHull.VS

section Correction

variable {ℓ : ℝ}

private lemma corr_succ (hl : 0 < ℓ) {K j : ℕ} (hj : j < K) :
    corr ℓ K (j+1) * ((ℓ/2+(K:ℝ)-(j+1)) * (5*ℓ/2+K+(j+1))) =
      corr ℓ K j * (K-j : ℝ) * (3*ℓ+K+j) := by
  have h1 : 0 < ℓ/2 + ((K-(j+1) : ℕ) : ℝ) := by positivity
  have h2 : 0 < 5*ℓ/2+K+((j+1 : ℕ) : ℝ) := by positivity
  have h3 : ℓ/2 + (K:ℝ) - (j+1) = ℓ/2 + ((K-(j+1) : ℕ) : ℝ) := by
    rw [Nat.cast_sub hj, Nat.cast_succ]
    ring
  rw [h3, ← Nat.cast_succ, ← Nat.cast_sub hj.le]
  simp only [corr, Z, prod_range_succ, Nat.descFactorial_succ, Nat.cast_mul]
  field_simp

/-- A single comparison works on both sides of the parameter ℓ = 2. -/
private lemma corr_decay (hl : 0 < ℓ) {K j : ℕ} (hj : j < K) :
    ((K:ℝ) - (j+1) + min (ℓ/2) 1) * corr ℓ K (j+1) ≤
      ((K:ℝ) - j) * corr ℓ K j := by
  have hk : (j:ℝ)+1 ≤ K := by exact_mod_cast hj
  have h : ((K:ℝ) - (j+1) + min (ℓ/2) 1) * (3*ℓ+K+j) ≤
      (ℓ/2+(K:ℝ)-(j+1)) * (5*ℓ/2+K+(j+1)) := by
    rcases le_total (ℓ/2) 1 with h | h
    · rw [min_eq_left h, show (K:ℝ) - (j+1) + ℓ/2 = ℓ/2+K-(j+1) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    · rw [min_eq_right h]
      have hp : 0 ≤ (ℓ/2-1) * (5*ℓ/2+2*j+1) :=
        mul_nonneg (sub_nonneg.mpr h) (by positivity)
      linarith only [hp]
  have hd : 0 < (ℓ/2+(K:ℝ)-(j+1)) * (5*ℓ/2+K+(j+1)) :=
    mul_pos (by linarith) (by positivity)
  apply (mul_le_mul_iff_left₀ hd).mp
  rw [mul_assoc _ (corr _ _ (j+1)), corr_succ hl hj]
  convert mul_le_mul_of_nonneg_left h
    (mul_nonneg (show 0 ≤ (K:ℝ)-j by linarith) (corr_nonneg hl K j)) using 1
  ring

private lemma corr_zero_bound (hl : 0 < ℓ) (K : ℕ) :
    corr ℓ K 0 ≤ 1 / (min (ℓ/2) 1)^2 := by
  let b := min (ℓ/2) 1
  have hb : 0 < b := lt_min (by positivity) zero_lt_one
  have hb1 : b * (K+1:ℝ) ≤ ℓ/2 + K := by
    rw [mul_add, mul_one, add_comm]
    exact add_le_add (min_le_left _ _) (mul_le_of_le_one_left (by positivity) (min_le_right _ _))
  have hb2 : b * (K+1:ℝ) ≤ 5*ℓ/2 + K := by linarith
  calc
    corr ℓ K 0 = (K+1:ℝ)^2 / ((ℓ/2+K)*(5*ℓ/2+K)) := by
      simp [corr, Z, div_eq_mul_inv]
      exact Or.inl (mul_comm _ _)
    _ ≤ 1 / b^2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have hp := mul_le_mul hb1 hb2 (by positivity) (by positivity)
      linarith only [hp]

/-- An upper bound over the lower half, and a uniform bound on the mean over
the whole cutoff interval. We use the potential `(K - j + b) * corr ℓ K j`,
where `b = min (ℓ/2) 1`. -/
theorem corr_bound (hl : 0 < ℓ) :
    ∃ B : ℝ, 0 < B ∧ (∀ K j, 2*j ≤ K → corr ℓ K j ≤ B) ∧
      (∀ K, (∑ j ∈ range (K+1), corr ℓ K j) ≤ B * (K+1:ℝ)) := by
  let b := min (ℓ/2) 1
  let C := 1 / b^2
  have hb : 0 < b := lt_min (by positivity) zero_lt_one
  have hb1 : b ≤ 1 := min_le_right _ _
  have hc : 0 < C := by unfold C; positivity
  have htel (K j : ℕ) (hj : j ≤ K) :
      ((K:ℝ)-j+b)*corr ℓ K j + b * ∑ i ∈ range j, corr ℓ K i ≤ ((K:ℝ)+b)*C := by
    induction j with
    | zero =>
      simp only [Nat.cast_zero, sub_zero, sum_range_zero, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (corr_zero_bound hl K) (by positivity)
    | succ j ih =>
      rw [sum_range_succ, Nat.cast_succ, mul_add]
      have hs : ((K:ℝ)-(j+1)+b) * corr ℓ K (j+1) ≤ ((K:ℝ)-j) * corr ℓ K j :=
        corr_decay hl hj
      linarith only [ih (by omega), hs]
  refine ⟨2*C + C/b, by positivity, ?_, ?_⟩
  · intro K j hj
    have hk : 2*(j:ℝ) ≤ K := by exact_mod_cast hj
    have hp : 0 < (K:ℝ)-j+b := by linarith
    have hs : 0 ≤ b * ∑ i ∈ range j, corr ℓ K i :=
      mul_nonneg hb.le (sum_nonneg fun i _ => corr_nonneg hl K i)
    refine le_trans ?_ (le_add_of_nonneg_right (show 0 ≤ C/b by positivity))
    apply (mul_le_mul_iff_right₀ hp).mp
    calc
      _ ≤ ((K:ℝ)+b)*C := by linarith only [htel K j (by omega), hs]
      _ ≤ ((K:ℝ)-j+b) * (2*C) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) hc.le
  · intro K
    have h := htel K K le_rfl
    rw [sub_self, zero_add] at h
    apply (mul_le_mul_iff_right₀ hb).mp
    calc
      _ ≤ ((K:ℝ)+b)*C := by rw [sum_range_succ, mul_add, add_comm]; exact h
      _ ≤ ((K:ℝ)+1)*C := mul_le_mul_of_nonneg_right (by linarith) hc.le
      _ = b * (C/b * (K+1:ℝ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by positivity)) (by positivity)) hb.le

end Correction

section Residue

variable {ℓ : ℝ}

theorem R_half_nonneg (ℓ : ℝ) (j : ℕ) : 0 ≤ (R ℓ j).eval (1/2) := by
  rw [eval_R]
  exact sq_nonneg _

private theorem R_half_decay (hl : 0 < ℓ) (j : ℕ) :
    ((1+3*ℓ)/2+j) * (R ℓ (j+1)).eval (1/2) ≤
      ((1+ℓ)/2+j+ℓ*(1/2)) * (R ℓ j).eval (1/2) := by
  have hd : 0 < (1+3*ℓ)/2+j := by positivity
  have h : ((1+3*ℓ)/2+j)^2 * (R ℓ (j+1)).eval (1/2) =
      ((1+ℓ)/2+j+ℓ*(1/2))^2 * (R ℓ j).eval (1/2) := by
    rw [eval_R, eval_R]
    simp only [denom, prod_range_succ, mul_inv]
    field_simp
  apply (mul_le_mul_iff_right₀ hd).mp
  rw [← mul_assoc, ← pow_two, h, ← mul_assoc, pow_two]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (R_half_nonneg _ _)

theorem R_antitone (hl : 0 < ℓ) : Antitone (fun j => (R ℓ j).eval (1/2)) := by
  refine antitone_nat_of_succ_le fun j => ?_
  apply (mul_le_mul_iff_right₀ (show 0 < (1+3*ℓ)/2+j by positivity)).mp
  exact (R_half_decay hl j).trans
    (mul_le_mul_of_nonneg_right (by linarith) (R_half_nonneg _ _))

/-- The series controlling all fixed-order angular derivatives is summable. -/
theorem summable_R (hl : 0 < ℓ) :
    Summable (fun j => (R ℓ j).eval (1/2) / mass ℓ j) := by
  let c := (1+3*ℓ)/ℓ
  have hc : 0 < c := by unfold c; positivity
  have hdiff (j : ℕ) : (R ℓ j).eval (1/2) / mass ℓ j ≤
      c * ((R ℓ j).eval (1/2) - (R ℓ (j+1)).eval (1/2)) := by
    have hpos := mass_pos hl j
    have hd : 2 * ((1+3*ℓ)/2+j) ≤ (1+3*ℓ) * mass ℓ j := by
      rw [mass]
      field_simp
      nlinarith
    have hnn : 0 ≤ (R ℓ j).eval (1/2) - (R ℓ (j+1)).eval (1/2) :=
      sub_nonneg.mpr (R_antitone hl (Nat.le_succ j))
    rw [div_le_iff₀ hpos]
    apply (mul_le_mul_iff_right₀ hl).mp
    calc
      _ ≤ 2 * ((1+3*ℓ)/2+j) * ((R ℓ j).eval (1/2) - (R ℓ (j+1)).eval (1/2)) := by
        linarith only [R_half_decay hl j]
      _ ≤ _ := (mul_le_mul_of_nonneg_right hd hnn).trans_eq (by unfold c; field_simp)
  refine summable_of_sum_range_le (c := c)
    (fun j => div_nonneg (R_half_nonneg _ _) (mass_pos hl j).le) fun N => ?_
  calc
    _ ≤ ∑ j ∈ range N, c * ((R ℓ j).eval (1/2) - (R ℓ (j+1)).eval (1/2)) :=
      sum_le_sum fun j _ => hdiff j
    _ ≤ c := by
      rw [← mul_sum, sum_range_sub' (fun j => (R ℓ j).eval (1/2)), R_zero, Polynomial.eval_one]
      exact mul_le_of_le_one_right hc.le (sub_le_self _ (R_half_nonneg _ _))

/-- A positive lower bound for the monotone residues would imply summability
of the harmonic series. -/
theorem tendsto_R_zero (hl : 0 < ℓ) :
    Tendsto (fun j => (R ℓ j).eval (1/2)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha =>
    Eventually.of_forall (fun j => ha.trans_le (R_half_nonneg ℓ j)), ?_⟩
  intro a ha
  have hex : ∃ j, (R ℓ j).eval (1/2) < a := by
    by_contra! hall
    apply Real.not_summable_one_div_natCast
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ ((summable_R hl).mul_left
      ((1+ℓ⁻¹)/a))
    intro j
    by_cases hj : j = 0
    · subst j
      simp only [Nat.cast_zero, div_zero]
      exact mul_nonneg (by positivity) (div_nonneg (R_half_nonneg _ _) (mass_pos hl _).le)
    have hj1 : 1 ≤ (j:ℝ) := Nat.one_le_cast_iff_ne_zero.mpr hj
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (mass_pos hl j), one_mul]
    calc
      _ ≤ (1+ℓ⁻¹) * j := by rw [mass, div_eq_mul_inv, add_mul, one_mul, mul_comm ℓ⁻¹]; gcongr
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc
          _ = (1+ℓ⁻¹)/a * a := (div_mul_cancel₀ _ ha.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (hall j) (by positivity)
  obtain ⟨j, hj⟩ := hex
  exact (eventually_ge_atTop j).mono fun _ h => (R_antitone hl h).trans_lt hj

end Residue

end ScalarHull.VS
