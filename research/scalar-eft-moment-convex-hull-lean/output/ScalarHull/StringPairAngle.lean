import ScalarHull.StringPairDef
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Angular partial fractions of a corrected residue

At a fixed level `j`, the reflection `b ↦ 3ℓ+j-b` identifies each pair of
angular poles.  In the invariant variable `b (3ℓ+j-b)` the squared residue
is a polynomial of degree at most `j`.  Ordinary Lagrange interpolation at
the `j+1` paired poles gives the full decomposition as a formal power series.
-/

noncomputable section
open Finset
namespace ScalarHull.VS

section Polynomial
open Polynomial

private def root (ℓ : ℝ) (i : ℕ) : ℝ := (1+3*ℓ)/2+i

/-- Numerator in the reflection-invariant angular variable. -/
private def pairPoly (ℓ : ℝ) (j : ℕ) : ℝ[X] :=
  C ((denom ℓ j)⁻¹ ^ 2) *
    ∏ i ∈ range j, (C (root ℓ i * (3*ℓ+j-root ℓ i)) - X)

private theorem pairPoly_degree (ℓ : ℝ) (j : ℕ) : (pairPoly ℓ j).natDegree ≤ j := by
  unfold pairPoly
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  calc
    _ ≤ ∑ _i ∈ range j, (1 : ℕ) := sum_le_sum fun i _ =>
      (natDegree_sub_le _ _).trans (by rw [natDegree_C, natDegree_X]; decide)
    _ = j := by simp

/-- Pair the i-th factor with the one at j-1-i. -/
private theorem eval₂_pairPoly {A : Type*} [CommRing A] (c : ℝ →+* A) (b : A)
    (ℓ : ℝ) (j : ℕ) :
    (pairPoly ℓ j).eval₂ c (b * (c (3*ℓ+j) - b)) =
      ((∏ i ∈ range j, (c (root ℓ i) - b)) * c (denom ℓ j)⁻¹)^2 := by
  let f := fun i => c (root ℓ i) - b
  have hprod : ∀ i ∈ range j,
      c (root ℓ i * (3*ℓ+j-root ℓ i)) - b * (c (3*ℓ+j) - b) =
        f i * f (j-1-i) := by
    intro i hi
    have hi' := mem_range.mp hi
    have he : root ℓ (j-1-i) = 3*ℓ+j - root ℓ i := by
      unfold root
      rw [show j-1-i = j-(i+1) by omega, Nat.cast_sub (by omega : i+1 ≤ j),
        Nat.cast_add, Nat.cast_one]
      ring
    dsimp only [f]
    rw [he, map_mul, map_sub]
    ring
  simp only [pairPoly, eval₂_mul, eval₂_C, eval₂_finsetProd, eval₂_sub, eval₂_X]
  rw [map_pow, prod_congr rfl hprod, prod_mul_distrib, prod_range_reflect]
  change _ = ((∏ i ∈ range j, f i) * c (denom ℓ j)⁻¹)^2
  ring

private theorem eval_pairPoly_node (ℓ : ℝ) (j k : ℕ) :
    (pairPoly ℓ j).eval (pairNode ℓ j k) = pairValue ℓ j k := by
  have he := eval₂_pairPoly (RingHom.id ℝ) (-(k : ℝ)) ℓ j
  simp only [RingHom.id_apply, eval₂_id, sub_neg_eq_add] at he
  rw [show pairNode ℓ j k = -(k : ℝ) * (3*ℓ+j+k) by unfold pairNode; ring, he, pairValue]
  apply congrArg (fun x : ℝ => (x * (denom ℓ j)⁻¹)^2)
  exact prod_congr rfl fun i _ => by unfold root; ring

private theorem pairNode_inj {ℓ : ℝ} (hl : 0 < ℓ) (j : ℕ) :
    Function.Injective (pairNode ℓ j) := by
  intro k m he
  have hp : 0 < 3*ℓ+(j : ℝ)+k+m := by positivity
  have h0 : ((k : ℝ)-m) * (3*ℓ+j+k+m) = 0 := by
    unfold pairNode at he
    linear_combination -he
  exact Nat.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hp.ne'))

private theorem pairPoly_interpolate {ℓ : ℝ} (hl : 0 < ℓ) {K j : ℕ} (hj : j ≤ K) :
    pairPoly ℓ j = Lagrange.interpolate (Icc (K-j) K) (pairNode ℓ j) (pairValue ℓ j) := by
  refine Lagrange.eq_interpolate_of_eval_eq _ (pairNode_inj hl j).injOn ?_
    (fun k _ => eval_pairPoly_node ℓ j k)
  apply (degree_le_of_natDegree_le (pairPoly_degree ℓ j)).trans_lt
  rw [Nat.card_Icc, show K+1-(K-j) = j+1 by omega]
  exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self j)

end Polynomial

open PowerSeries

private def angleB (ℓ : ℝ) : PowerSeries ℝ := C ℓ - C ℓ * X

private def angleC (ℓ : ℝ) (j : ℕ) : PowerSeries ℝ := C (3*ℓ+j) - angleB ℓ

private def angle (ℓ : ℝ) (j : ℕ) : PowerSeries ℝ := angleB ℓ * angleC ℓ j

private theorem eval_pairPoly_angle (ℓ : ℝ) (j : ℕ) :
    (pairPoly ℓ j).eval₂ C (angle ℓ j) = (R ℓ j : PowerSeries ℝ) := by
  have hf : ∀ i ∈ range j, C (root ℓ i) - angleB ℓ = C ((1+ℓ)/2+i) + C ℓ * X := by
    intro i _
    rw [show root ℓ i = (1+ℓ)/2+i+ℓ by unfold root; ring, map_add, angleB]
    ring
  rw [angle, angleC, eval₂_pairPoly, prod_congr rfl hf, ← Polynomial.eval₂_C_X_eq_coe]
  simp only [R, Polynomial.eval₂_pow, Polynomial.eval₂_mul, Polynomial.eval₂_finsetProd,
    Polynomial.eval₂_C, Polynomial.eval₂_add, Polynomial.eval₂_X]

private theorem angle_sub_node (ℓ : ℝ) (j k : ℕ) :
    angle ℓ j - C (pairNode ℓ j k) =
      (angleB ℓ + C (k : ℝ)) * (angleC ℓ j + C (k : ℝ)) := by
  simp only [angle, angleC, pairNode, map_neg, map_mul, map_add]
  ring

private theorem angleB_prod (ℓ : ℝ) {K j : ℕ} (hj : j ≤ K) :
    (∏ k ∈ Icc (K-j) K, (angleB ℓ + C (k : ℝ))) =
      ∏ i ∈ range (j+1), (C (ℓ+(K-i : ℕ)) - C ℓ * X) := by
  symm
  refine prod_bij (fun i _ => K-i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_range] at hi
    rw [mem_Icc]
    omega
  · intro i hi n hn h
    rw [mem_range] at hi hn
    omega
  · intro k hk
    rw [mem_Icc] at hk
    exact ⟨K-k, mem_range.mpr (by omega), by omega⟩
  · intro i _
    rw [angleB, map_add]
    ring

private theorem angleC_prod (ℓ : ℝ) {K j : ℕ} (hj : j ≤ K) :
    (∏ k ∈ Icc (K-j) K, (angleC ℓ j + C (k : ℝ))) =
      ∏ i ∈ range (j+1), (C (2*ℓ+K+i) - C (-ℓ) * X) := by
  symm
  refine prod_bij (fun i _ => K-j+i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_range] at hi
    rw [mem_Icc]
    omega
  · intro i _ n _ h
    omega
  · intro k hk
    rw [mem_Icc] at hk
    exact ⟨k-(K-j), mem_range.mpr (by omega), by omega⟩
  · intro i _
    simp only [angleC, angleB, map_add, map_mul, map_neg, map_ofNat, Nat.cast_add,
      Nat.cast_sub hj, map_sub]
    ring

private theorem angle_prod_mul_E {ℓ : ℝ} (hl : 0 < ℓ) {K j : ℕ} (hj : j ≤ K) :
    (∏ k ∈ Icc (K-j) K, (angle ℓ j - C (pairNode ℓ j k))) * E ℓ K j =
      C (Z ℓ K j) := by
  simp only [angle_sub_node, E, prod_mul_distrib]
  rw [angleB_prod ℓ hj, angleC_prod ℓ hj, mul_left_comm, mul_mul_mul_comm,
    ← prod_mul_distrib, ← prod_mul_distrib]
  have h1 (i : ℕ) : (C (ℓ+(K-i : ℕ)) - C ℓ * X) * geomLine ℓ (ℓ+(K-i : ℕ))⁻¹ = 1 :=
    geomLine_spec _ (mul_inv_cancel₀ (by positivity))
  have h2 (i : ℕ) : (C (2*ℓ+K+i) - C (-ℓ) * X) * geomLine (-ℓ) (2*ℓ+K+i)⁻¹ = 1 :=
    geomLine_spec _ (mul_inv_cancel₀ (by positivity))
  simp only [h1, h2, prod_const_one, mul_one]

private theorem angle_mul_residueSeries {ℓ : ℝ} (hl : 0 < ℓ) (j k : ℕ) :
    (angle ℓ j - C (pairNode ℓ j k)) * residueSeries (mass ℓ j) (mass ℓ k) =
      C (ℓ * (3*ℓ+j+2*k)) := by
  have hm (i : ℕ) : ℓ * mass ℓ i = ℓ+i := by
    rw [mass, mul_add, mul_one, mul_div_cancel₀ _ hl.ne']
  have h1 : (angleB ℓ + C (k : ℝ)) * geomLine 1 (mass ℓ k)⁻¹ = C ℓ := by
    have he : angleB ℓ + C (k : ℝ) = C ℓ * (C (mass ℓ k) - X) := by
      rw [mul_sub, ← map_mul, hm, map_add, angleB]
      ring
    have hg : (C (mass ℓ k) - X) * geomLine 1 (mass ℓ k)⁻¹ = 1 := by
      simpa only [map_one, one_mul] using
        geomLine_spec 1 (mul_inv_cancel₀ (mass_pos hl k).ne')
    rw [he, mul_assoc, hg, mul_one]
  have h2 : (angleC ℓ j + C (k : ℝ)) * geomLine (-1) (mass ℓ k + mass ℓ j)⁻¹ = C ℓ := by
    have he : angleC ℓ j + C (k : ℝ) = C ℓ * (C (mass ℓ k + mass ℓ j) + X) := by
      rw [mul_add, ← map_mul, mul_add, hm, hm]
      simp only [angleC, angleB, map_add, map_mul, map_ofNat]
      ring
    rw [he, mul_assoc, geomLine_neg_spec (add_pos (mass_pos hl k) (mass_pos hl j)), mul_one]
  rw [angle_sub_node, residueSeries]
  calc
    _ = (angleB ℓ + C (k : ℝ)) * geomLine 1 (mass ℓ k)⁻¹ * (angleC ℓ j + C (k : ℝ)) +
        (angleC ℓ j + C (k : ℝ)) * geomLine (-1) (mass ℓ k + mass ℓ j)⁻¹ *
          (angleB ℓ + C (k : ℝ)) := by ring
    _ = _ := by
      rw [h1, h2]
      simp only [angleC, map_mul, map_add, map_ofNat]
      ring

private theorem erase_mul_E {ℓ : ℝ} (hl : 0 < ℓ) {K j k : ℕ} (hj : j ≤ K)
    (hk : k ∈ Icc (K-j) K) :
    (∏ i ∈ (Icc (K-j) K).erase k, (angle ℓ j - C (pairNode ℓ j i))) * E ℓ K j =
      C (Z ℓ K j / (ℓ * (3*ℓ+j+2*k))) * residueSeries (mass ℓ j) (mass ℓ k) := by
  let d := ℓ * (3*ℓ+j+2*k)
  have hd : d ≠ 0 := by unfold d; positivity
  let D := angle ℓ j - C (pairNode ℓ j k)
  let F := (∏ i ∈ (Icc (K-j) K).erase k, (angle ℓ j - C (pairNode ℓ j i))) * E ℓ K j
  let L := residueSeries (mass ℓ j) (mass ℓ k)
  have hF : D * F = C (Z ℓ K j) := by
    unfold D F
    rw [← mul_assoc, mul_prod_erase _ (fun i => angle ℓ j - C (pairNode ℓ j i)) hk,
      angle_prod_mul_E hl hj]
  have hL : D * L = C d := angle_mul_residueSeries hl j k
  change F = C (Z ℓ K j / d) * L
  calc
    F = C d⁻¹ * (D * L) * F := by rw [hL, ← map_mul, inv_mul_cancel₀ hd, map_one, one_mul]
    _ = C d⁻¹ * (D * F) * L := by ring
    _ = C (Z ℓ K j / d) * L := by rw [hF, ← map_mul, div_eq_mul_inv, mul_comm d⁻¹]

/-- One Lagrange expansion at level j. The zero weights allow the same cutoff
on both indices. -/
theorem R_mul_E_eq_pair_sum {ℓ : ℝ} (hl : 0 < ℓ) {K j : ℕ} (hj : j ≤ K) :
    (R ℓ j : PowerSeries ℝ) * E ℓ K j =
      ∑ k ∈ range (K+1), C (pairWeight ℓ K j k) * residueSeries (mass ℓ j) (mass ℓ k) := by
  have hs : Icc (K-j) K ⊆ range (K+1) := by
    intro k hk
    rw [mem_Icc] at hk
    exact mem_range.mpr (by omega)
  rw [← sum_subset
      (f := fun k => C (pairWeight ℓ K j k) * residueSeries (mass ℓ j) (mass ℓ k)) hs (by
    intro k hk hkn
    rw [mem_range] at hk
    rw [mem_Icc] at hkn
    rw [pairWeight, ite_eq_right (by omega), map_zero, zero_mul])]
  rw [← eval_pairPoly_angle, pairPoly_interpolate hl hj, Lagrange.interpolate_eq_sum,
    Polynomial.eval₂_finsetSum, Finset.sum_mul]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_Icc.mp hk
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_finsetProd]
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
  rw [mul_assoc, erase_mul_E hl hj hk, ← mul_assoc, ← map_mul, pairWeight, ite_eq_left (by omega)]
  congr 2
  simp only [div_eq_mul_inv]
  ring

end ScalarHull.VS
