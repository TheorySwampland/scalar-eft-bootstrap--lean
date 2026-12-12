import ScalarHull.StringPairDef
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Reciprocity of the two-channel weights

The angular interpolation nodes at level j have pairwise differences
(i−k)(3ℓ+j+k+i). The missing second factor at i=k is supplied by the
propagator normalization. The two resulting products lead to a symmetric
formula, including a sign from the nodes below k.
-/

noncomputable section
open Finset
namespace ScalarHull.VS

private theorem pairValue_eq {ℓ : ℝ} (hl : 0 < ℓ) (j k : ℕ) :
    pairValue ℓ j k = (denom ℓ (j+k) / (denom ℓ k * denom ℓ j))^2 := by
  have h : denom ℓ (j+k) = denom ℓ k *
      ∏ i ∈ range j, ((1+3*ℓ)/2+k+i) := by
    rw [Nat.add_comm j k, denom, prod_range_add, denom]
    simp only [Nat.cast_add, add_assoc]
  have hk := (denom_pos hl k).ne'
  rw [pairValue, h, mul_div_mul_left _ _ hk]
  simp only [div_eq_mul_inv]

private def fallingSign (m : ℕ) : ℝ := ∏ i ∈ range m, ((i : ℝ) - m)

private theorem erase_diff_prod {l k K : ℕ} (hl : l ≤ k) (hk : k ≤ K) :
    (∏ i ∈ (Icc l K).erase k, ((i : ℝ) - k)) =
      fallingSign (k-l) * (Nat.factorial (K-k) : ℝ) := by
  have hs : (Icc l K).erase k = Ico l k ∪ Ico (k+1) (K+1) := by
    ext i
    simp only [mem_erase, mem_Icc, mem_union, mem_Ico]
    omega
  have hd : Disjoint (Ico l k) (Ico (k+1) (K+1)) := by
    rw [disjoint_left]
    intro i hi hi'
    rw [mem_Ico] at hi hi'
    omega
  rw [hs, prod_union hd, prod_Ico_eq_prod_range, prod_Ico_eq_prod_range,
    show K+1-(k+1) = K-k by omega]
  apply congrArg₂ (· * ·)
  · refine prod_congr rfl fun i _ => ?_
    rw [Nat.cast_add, Nat.cast_sub hl]
    ring
  · calc
      _ = ∏ i ∈ range (K-k), ((i : ℝ)+1) := by
        refine prod_congr rfl fun i _ => ?_
        push_cast
        ring
      _ = _ := by exact_mod_cast prod_range_add_one_eq_factorial (K-k)

private def rising (x : ℝ) (n : ℕ) : ℝ := ∏ i ∈ range n, (x+i)

private theorem rising_ne {x : ℝ} (hx : 0 < x) (n : ℕ) : rising x n ≠ 0 :=
  (show 0 < rising x n from prod_pos fun _ _ => by positivity).ne'

private theorem residue_prod {ℓ : ℝ} (hl : 0 < ℓ) {K j : ℕ} (hj : j ≤ K) (k : ℕ) :
    (∏ i ∈ Icc (K-j) K, (3*ℓ+j+k+i)) =
      rising (3*ℓ+K) (j+k+1) / rising (3*ℓ+K) k := by
  apply (eq_div_iff (rising_ne (by positivity) k)).mpr
  rw [mul_comm, show j+k+1 = k+(j+1) by omega, rising, rising, prod_range_add,
    ← Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range, show K+1-(K-j) = j+1 by omega]
  refine congrArg (fun v => (∏ i ∈ range k, (3*ℓ+K+i)) * v) ?_
  refine prod_congr rfl fun i _ => ?_
  rw [Nat.cast_add, Nat.cast_sub hj, Nat.cast_add]
  ring

private theorem divisor_eq {ℓ : ℝ} (hl : 0 < ℓ) {K j k : ℕ}
    (hj : j ≤ K) (hk : k ≤ K) (h : K ≤ j+k) :
    (∏ i ∈ (Icc (K-j) K).erase k, (pairNode ℓ j k - pairNode ℓ j i)) *
      (ℓ * (3*ℓ+j+2*k)) =
    (fallingSign (j+k-K) * (Nat.factorial (K-k) : ℝ)) *
      (rising (3*ℓ+K) (j+k+1) / rising (3*ℓ+K) k) * ℓ := by
  have hm : k ∈ Icc (K-j) K := mem_Icc.mpr ⟨by omega, hk⟩
  have he (i : ℕ) : pairNode ℓ j k - pairNode ℓ j i =
      ((i : ℝ)-k)*(3*ℓ+j+k+i) := by
    unfold pairNode
    ring
  simp only [he, prod_mul_distrib]
  rw [erase_diff_prod (by omega : K-j ≤ k) hk, show k-(K-j)=j+k-K by omega,
    ← residue_prod hl hj k,
    ← prod_erase_mul _ (fun i : ℕ => 3*ℓ+j+k+i) hm]
  ring

private theorem weight_formula {ℓ : ℝ} (hl : 0 < ℓ) {K j k : ℕ}
    (hj : j ≤ K) (hk : k ≤ K) (h : K ≤ j+k) :
    pairWeight ℓ K j k =
      (((K : ℝ)+1)^2 * rising (3*ℓ+K) j * ((K.factorial : ℝ) / (K-j).factorial)) *
      (denom ℓ (j+k) / (denom ℓ k * denom ℓ j))^2 /
      ((fallingSign (j+k-K) * ((K-k).factorial : ℝ)) *
        (rising (3*ℓ+K) (j+k+1) / rising (3*ℓ+K) k) * ℓ) := by
  have hf : (K.descFactorial j : ℝ) = (K.factorial : ℝ) / (K-j).factorial := by
    apply (eq_div_iff (by positivity)).mpr
    rw [mul_comm]
    exact_mod_cast Nat.factorial_mul_descFactorial hj
  rw [pairWeight, ite_eq_left h, div_div, divisor_eq hl hj hk h,
    Z, hf, pairValue_eq hl]
  rfl

/-- Symmetry needed to pair the two orientations of every exchange.
No positivity of individual finite interpolation weights is required. -/
theorem pairWeight_comm {ℓ : ℝ} (hl : 0 < ℓ) {K j k : ℕ} (hj : j ≤ K) (hk : k ≤ K) :
    pairWeight ℓ K j k = pairWeight ℓ K k j := by
  by_cases h : K ≤ j+k
  · rw [weight_formula hl hj hk h, weight_formula hl hk hj (by omega), Nat.add_comm k j]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  · rw [pairWeight, pairWeight, ite_eq_right h, ite_eq_right (show ¬ K ≤ k+j by omega)]

end ScalarHull.VS
