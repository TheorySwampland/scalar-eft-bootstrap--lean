import ScalarHull.Basic
import ScalarHull.Crossing
import ScalarHull.AtomThree

/-! # Assembly of a common representing measure

The converse interface is for formal moments, with the precise integration
conditions of (F3). It makes no inference from analytic positivity or a cutoff.
-/

noncomputable section
open MeasureTheory ResearchAtlas.Atlas0102ScalarEftMomentConvexHull

namespace ScalarHull

/-- One probability measure with integrable angular moments that realizes all
the dispersive rows gives a feasible coefficient vector. -/
theorem feasible_of_disp {g : Coefficients} {p : Measure SpectralPoint}
    (hp : p Set.univ = 1) (hi : ∀ n, Integrable (wave n) p)
    (he : ∀ r n, 2 ≤ r → coeffGrid g r n = disp (mixed p) r n) :
    Feasible g p := by
  let : IsProbabilityMeasure p := ⟨hp⟩
  refine ⟨?_, hp, ?_⟩
  · have hn := he 2 0 le_rfl
    have hm : mixed p 0 0 = 1 := by simp [mixed]
    rw [coeffGrid_two] at hn
    norm_num [disp, hm] at hn
    linarith
  · intro k q hk hq
    have hr : 2 ≤ k-q := by omega
    have ha := integral_moment_eq_disp hi (k-q) q hr
    have hb := he (k-q) q hr
    rw [coeffGrid] at hb
    rw [Nat.sub_add_cancel (show q ≤ k by omega)] at ha hb
    exact ⟨ha.1, hb.trans ha.2.symm⟩

/-- A usable three-shell criterion for a raw point of the coefficient body. -/
theorem feasible_three {x y z : ℕ → ℝ} {g : Coefficients}
    (hx : Spectrum 1 x) (hy : Spectrum (1/2) y) (hz : Spectrum (1/3) z)
    (hn : x 0 + y 0 + z 0 = 1)
    (hg : ∀ r n, 2 ≤ r → coeffGrid g r n =
      pole 1 x r n + pole (1/2) y r n + pole (1/3) z r n) :
    ∃ p, Feasible g p := by
  obtain ⟨p, hp, hi, hm⟩ := three_atoms x y z hx hy hz hn
  refine ⟨p, feasible_of_disp hp hi ?_⟩
  intro r n hr
  rw [hg r n hr]
  simp only [pole, disp, hm, pow_add, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  have aux (t : ℝ) (f : ℕ → ℝ) :
      (∑ a ∈ Finset.range (n+1),
        ((r+n-a).choose (n-a) : ℝ) * (-1 : ℝ) ^ (r+n-a) *
          (t^(r-2)*t^(n-a)*f a)) =
      ∑ a ∈ Finset.range (n+1), t^(r-2) *
        (((r+n-a).choose (n-a) : ℝ) * (-1 : ℝ) ^ (r+n-a) * t^(n-a)*f a) := by
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  rw [aux 1 x, aux (1/2) y, aux (1/3) z]
  ring

end ScalarHull
