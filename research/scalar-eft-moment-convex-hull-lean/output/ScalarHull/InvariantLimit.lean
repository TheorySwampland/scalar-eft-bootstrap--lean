import ScalarHull.Invariant
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Coefficientwise limits of crossing data

At each total degree the projection to the dispersion equations has closed
image. Choosing a preimage at each degree gives one coefficient vector on all
degrees, even when only the rows appearing in (F3) are known to converge.
-/

noncomputable section

open ResearchAtlas.Atlas0102ScalarEftMomentConvexHull Filter
open scoped Topology

namespace ScalarHull
namespace SymSeries

theorem zero : SymSeries 0 := by simpa [cst] using const 0

theorem one : SymSeries 1 := by simpa [cst] using const 1

theorem sub {f g : Series} (hf : SymSeries f) (hg : SymSeries g) : SymSeries (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem pow {f : Series} (hf : SymSeries f) (n : ℕ) : SymSeries (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Series} (h : ∀ i ∈ s, SymSeries (f i)) :
    SymSeries (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem prod {ι : Type*} {s : Finset ι} {f : ι → Series} (h : ∀ i ∈ s, SymSeries (f i)) :
    SymSeries (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self ..)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- An invariant numerator and a regular invariant denominator give an
invariant quotient, specified by clearing the denominator. -/
theorem clear {d b f : Series} (hd : SymSeries d) (hb : d * b = 1)
    (hf : SymSeries (d * f)) : SymSeries f := by
  have h := (hd.inv hb).mul hf
  rw [← mul_assoc, mul_comm b d, hb, one_mul] at h
  exact h

end SymSeries

/-- Row projection in total degree k+2, from (k+2,0) to (2,k). -/
private def degreeSlice (k : ℕ) (a : Grid) : Fin (k+1) → ℝ :=
  fun i => a (k - i.val + 2) i.val

private def crossingSlice (k : ℕ) : Coefficients →ₗ[ℝ] (Fin (k+1) → ℝ) where
  toFun g := degreeSlice k (coeffGrid g)
  map_add' g h := by rw [coeffGrid_add]; rfl
  map_smul' c g := by rw [coeffGrid_smul]; rfl

private theorem exists_coefficients_of_slices {A : Grid}
    (h : ∀ k, degreeSlice k A ∈ LinearMap.range (crossingSlice k)) :
    ∃ g : Coefficients, ∀ r n, 2 ≤ r → coeffGrid g r n = A r n := by
  have hex (k : ℕ) : ∃ g, crossingSlice k g = degreeSlice k A := h k
  choose g hg using hex
  refine ⟨fun t => g (2*t.1.1 + 3*t.1.2 - 2) t, fun r n hr => ?_⟩
  have hk := congrFun (hg (r+n-2)) (⟨n, by omega⟩ : Fin (r+n-2+1))
  change coeffGrid (g (r+n-2)) (r+n-2-n+2) n = A (r+n-2-n+2) n at hk
  rw [show r+n-2-n+2 = r by omega] at hk
  rw [← hk]
  simp only [coeffGrid, crossingCoefficient]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split
  · next hij => simp only [hij.1]
  · rfl

/-- The complete system of homogeneous crossing equations remains solvable
under coefficientwise limits of its rows with s-exponent at least two. -/
theorem exists_coefficients_of_grid_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → Grid} {A : Grid}
    (h : ∀ᶠ i in l, ∃ g : Coefficients, ∀ r n, 2 ≤ r → coeffGrid g r n = F i r n)
    (ht : ∀ r n, 2 ≤ r → Tendsto (fun i => F i r n) l (𝓝 (A r n))) :
    ∃ g : Coefficients, ∀ r n, 2 ≤ r → coeffGrid g r n = A r n := by
  apply exists_coefficients_of_slices
  intro k
  have hlim : Tendsto (fun i => degreeSlice k (F i)) l (𝓝 (degreeSlice k A)) := by
    exact tendsto_pi_nhds.mpr fun j => ht (k-j.val+2) j.val (by omega)
  apply (LinearMap.range (crossingSlice k)).isClosed_of_finiteDimensional.mem_of_tendsto hlim
  filter_upwards [h] with i hi
  obtain ⟨g, hg⟩ := hi
  exact ⟨g, funext fun j => hg (k-j.val+2) j.val (by omega)⟩

/-- A coefficientwise limit of regular rational expressions in the crossing
invariants supplies a common (F1) vector at every order in (F3). -/
theorem exists_coefficients_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → Series} {A : Grid} (h : ∀ᶠ i in l, SymSeries (F i))
    (ht : ∀ r n, 2 ≤ r → Tendsto (fun i => seriesCoeff (F i) r n) l (𝓝 (A r n))) :
    ∃ g : Coefficients, ∀ r n, 2 ≤ r → coeffGrid g r n = A r n :=
  exists_coefficients_of_grid_tendsto (F := fun i => seriesCoeff (F i))
    (h.mono fun _ hi => hi.exists_coefficients) ht

end ScalarHull
