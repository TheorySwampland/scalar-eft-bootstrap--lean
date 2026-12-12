import ScalarHull.Geometric
import ScalarHull.Atom
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # From positive angular series to a single spin distribution

At each angular order the two summation indices can be exchanged by positivity.
The order-independent weights are formed before removing spin zero.
-/

noncomputable section
open ResearchAtlas.Atlas0102ScalarEftMomentConvexHull
namespace ScalarHull

theorem Spectrum.zero_pos {t : ℝ} {x : ℕ → ℝ} (h : Spectrum t x) (hx : 0 < x 1) :
    0 < x 0 := by
  obtain ⟨w, hw, hs⟩ := h
  have h₀ : HasSum w (x 0) := by simpa [legendreCoefficient_eq_choose] using hs 0
  have hex : ∃ j, 0 < w j := by
    by_contra h'
    have hz (j : ℕ) : w j = 0 := le_antisymm (le_of_not_gt (fun hj => h' ⟨j, hj⟩)) (hw j)
    rw [← (hs 1).tsum_eq] at hx
    simp [hz] at hx
  obtain ⟨j, hj⟩ := hex
  rw [← h₀.tsum_eq]
  exact h₀.summable.tsum_pos hw j hj

theorem Spectrum.mul {t : ℝ} {x : ℕ → ℝ} (h : Spectrum t x) {k : ℝ} (hk : 0 ≤ k) :
    Spectrum t (fun n => k * x n) := by
  obtain ⟨w, hw, hs⟩ := h
  refine ⟨fun j => k * w j, fun j => mul_nonneg hk (hw j), fun n => ?_⟩
  exact ((hs n).mul_left k).congr_fun fun j => mul_assoc _ _ _

/-- Deleting spin zero subtracts a scalar from the zeroth moment only. -/
theorem spectrum_of_even_hasSum {t : ℝ} {x w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hs : ∀ n, HasSum (fun j => w j * (t^n * legendreCoefficient (2*j) n)) (x n)) :
    Spectrum t (fun n => x n - (if n = 0 then w 0 else 0)) := by
  refine ⟨fun j => w (j+1), fun j => hw _, fun n => ?_⟩
  have hh := (hasSum_nat_add_iff' 1).mpr (hs n)
  rw [Finset.sum_range_one] at hh
  have hz : w 0 * (t^n * legendreCoefficient (2*0) n) = if n = 0 then w 0 else 0 := by
    cases n <;> simp [legendreCoefficient_eq_choose]
  rw [hz] at hh
  exact hh

/-- Sum over a family of nonnegative weights, then apply the common observable.
Neither the summation over the weights nor its interchange depends on a cutoff. -/
theorem hasSum_weighted_columns {ι κ : Type*} (w : ι → κ → ℝ) (v : κ → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hv : ∀ j, 0 ≤ v j)
    {u : ι → ℝ} {x : ℝ} (hi : ∀ i, HasSum (fun j => w i j * v j) (u i))
    (ho : HasSum u x) : HasSum (fun j => (∑' i, w i j) * v j) x := by
  let f : ι × κ → ℝ := fun p => w p.1 p.2 * v p.2
  have hf : Summable f := by
    refine (summable_prod_of_nonneg (f := f)
      (fun p => mul_nonneg (hw p.1 p.2) (hv p.2))).mpr ⟨fun i => (hi i).summable, ?_⟩
    exact ho.summable.congr fun i => (hi i).tsum_eq.symm
  have h : HasSum f x := by
    have heq : (∑' p, f p) = x := (hf.hasSum.prod_fiberwise hi).unique ho
    rw [← heq]
    exact hf.hasSum
  have h' : HasSum (fun p : κ × ι => f p.swap) x := (Equiv.prodComm κ ι).hasSum_iff.mpr h
  apply h'.prod_fiberwise
  intro j
  change HasSum (fun i => w i j * v j) ((∑' i, w i j) * v j)
  rw [← tsum_mul_right]
  exact (h'.summable.prod_factor j).hasSum

/-- At inverse mass squared `t`, the monomials with weights `a` have the given
Taylor coefficients `x` after the substitution `1+2tu`. The weights in this
definition can be signed. Only the net weight of each monomial must be nonnegative
for the passage to a positive spin measure. -/
def AngularSum (t : ℝ) (a x : ℕ → ℝ) : Prop :=
  ∀ n, HasSum (fun k => a k * (((2*k).choose n : ℝ) * 2^n) * t^n) (x n)

theorem geoTerm_sum {y m : ℝ} (hy : 0 < y) (hm : 0 < m) :
    AngularSum y⁻¹ (geoTerm y m) (residue y m) := geoTerm_hasSum hy hm

namespace AngularSum

variable {t : ℝ} {a b x z : ℕ → ℝ}

theorem add (ha : AngularSum t a x) (hb : AngularSum t b z) :
    AngularSum t (fun k => a k + b k) (fun n => x n + z n) := by
  intro n
  exact ((ha n).add (hb n)).congr_fun fun k => by simp only [add_mul]

theorem sub (ha : AngularSum t a x) (hb : AngularSum t b z) :
    AngularSum t (fun k => a k - b k) (fun n => x n - z n) := by
  intro n
  exact ((ha n).sub (hb n)).congr_fun fun k => by simp only [sub_mul]

theorem mul (ha : AngularSum t a x) (c : ℝ) :
    AngularSum t (fun k => c * a k) (fun n => c * x n) := by
  intro n
  exact ((ha n).mul_left c).congr_fun fun k => by simp only [mul_assoc]

/-- A nonnegative even angular expansion and a positive conversion of each
monomial give a single spectrum after subtracting its constant scalar residue. -/
theorem spectrum_of_weights (ha : AngularSum t a x) (ht : 0 ≤ t)
    (hp : ∀ k, 0 ≤ a k) (c : ℕ → ℕ → ℝ) (hc : ∀ k j, 0 ≤ c k j)
    (he : ∀ k n, HasSum (fun j => c k j * legendreCoefficient (2*j) n)
      (((2*k).choose n : ℝ) * 2^n)) :
    ∃ s : ℝ, 0 ≤ s ∧ Spectrum t (fun n => x n - (if n = 0 then s else 0)) := by
  let w (j : ℕ) := ∑' k, a k * c k j
  have hw (j : ℕ) : 0 ≤ w j := tsum_nonneg fun k => mul_nonneg (hp k) (hc k j)
  have h (n : ℕ) :
      HasSum (fun j => w j * (t^n * legendreCoefficient (2*j) n)) (x n) := by
    refine hasSum_weighted_columns (fun k j => a k * c k j)
      (fun j => t^n * legendreCoefficient (2*j) n)
      (fun k j => mul_nonneg (hp k) (hc k j))
      (fun j => mul_nonneg (pow_nonneg ht n) (legendreCoefficient_nonneg _ _)) ?_ (ha n)
    intro k
    refine (((he k n).mul_left (a k)).mul_right (t^n)).congr_fun ?_
    intro j
    ring
  exact ⟨w 0, hw 0, spectrum_of_even_hasSum hw h⟩

end AngularSum
end ScalarHull
