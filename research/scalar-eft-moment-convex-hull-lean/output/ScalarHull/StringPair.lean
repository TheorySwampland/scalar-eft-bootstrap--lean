import ScalarHull.InvariantLimit
import ScalarHull.PropagatorSym
import ScalarHull.StringPairAngle
import ScalarHull.StringPairWeight

/-!
# Crossing of the finite corrected series

The coefficient of each oriented pair of levels is equal to that of its
reverse.  Combining both orientations gives a crossing-symmetric six-term
exchange.  This argument includes diagonal pairs and the zero cutoff.
-/

noncomputable section
open Finset PowerSeries
namespace ScalarHull.VS

private def oriented (ℓ : ℝ) (K j k : ℕ) : Series :=
  cst (pairWeight ℓ K j k) *
    (C (residueSeries (mass ℓ j) (mass ℓ k)) * (gs (mass ℓ j) + gt (mass ℓ j)))

private theorem finiteSeries_eq_oriented {ℓ : ℝ} (hl : 0 < ℓ) (K : ℕ) :
    finiteSeries ℓ K =
      ∑ j ∈ range (K+1), ∑ k ∈ range (K+1), oriented ℓ K j k := by
  unfold finiteSeries
  refine sum_congr rfl fun j hj => ?_
  rw [R_mul_E_eq_pair_sum hl (Nat.le_of_lt_succ (mem_range.mp hj)), map_sum, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [oriented, cst, map_mul, mul_assoc]

private theorem oriented_add_swap {ℓ : ℝ} (hl : 0 < ℓ) {K j k : ℕ}
    (hj : j ≤ K) (hk : k ≤ K) :
    oriented ℓ K j k + oriented ℓ K k j =
      cst (pairWeight ℓ K j k) * pair (mass ℓ j) (mass ℓ k) := by
  rw [oriented, oriented, pairWeight_comm hl hk hj, ← mul_add,
    pair_eq (mass_pos hl j) (mass_pos hl k)]

/-- A symmetric matrix of two-channel exchanges represents the whole finite
correction. The factor one-half accounts for the two orientations. -/
theorem finiteSeries_eq_pair_sum {ℓ : ℝ} (hl : 0 < ℓ) (K : ℕ) :
    finiteSeries ℓ K = cst (1/2) *
      ∑ j ∈ range (K+1), ∑ k ∈ range (K+1),
        cst (pairWeight ℓ K j k) * pair (mass ℓ j) (mass ℓ k) := by
  have hf := finiteSeries_eq_oriented hl K
  have hg : finiteSeries ℓ K =
      ∑ j ∈ range (K+1), ∑ k ∈ range (K+1), oriented ℓ K k j := by
    rw [hf, sum_comm]
  have hh : cst (1/2) * 2 = 1 := by
    simpa only [cst, map_mul, map_ofNat, map_one] using
      congrArg cst (show (1/2 : ℝ) * 2 = 1 by norm_num)
  calc
    _ = cst (1/2) * (finiteSeries ℓ K + finiteSeries ℓ K) := by
      rw [← two_mul, ← mul_assoc, hh, one_mul]
    _ = _ := by
      apply congrArg (cst (1/2) * ·)
      refine (congrArg₂ (· + ·) hf hg).trans ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [← sum_add_distrib]
      exact sum_congr rfl fun k hk => oriented_add_swap hl
        (Nat.le_of_lt_succ (mem_range.mp hj)) (Nat.le_of_lt_succ (mem_range.mp hk))

/-- Exact crossing in the iterated formal series ring for every finite cutoff
and every positive real inverse level spacing. -/
theorem sym_finiteSeries {ℓ : ℝ} (hl : 0 < ℓ) (K : ℕ) : SymSeries (finiteSeries ℓ K) := by
  rw [finiteSeries_eq_pair_sum hl K]
  refine .mul (.const _) (.sum fun j _ => .sum fun k _ => ?_)
  exact .mul (.const _) (sym_pair (mass_pos hl j) (mass_pos hl k))

end ScalarHull.VS
