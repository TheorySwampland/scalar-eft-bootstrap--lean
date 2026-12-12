import ScalarHull.Hull

/-! # Inclusion of the entire proposed hull in the coefficient body

The same convex combination of the two probability measures realizes every
coefficient. Taking the optimal slice is unnecessary for this direction.
-/

noncomputable section
open MeasureTheory ResearchAtlas.Atlas0102ScalarEftMomentConvexHull

namespace ScalarHull

theorem feasible_mix {g h : Coefficients} {p q : Measure SpectralPoint}
    (hp : Feasible g p) (hq : Feasible h q)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Feasible (a • g + b • h) (ENNReal.ofReal a • p + ENNReal.ofReal b • q) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp.1, hq.1, mul_one, hab]
  · rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, hp.2.1, hq.2.1,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add ha hb, hab,
      ENNReal.ofReal_one]
  intro k n hk hn
  obtain ⟨ip, ep⟩ := hp.2.2 k n hk hn
  obtain ⟨iq, eq⟩ := hq.2.2 k n hk hn
  have ia : Integrable (moment k n) (ENNReal.ofReal a • p) :=
    ip.smul_measure ENNReal.ofReal_ne_top
  have ib : Integrable (moment k n) (ENNReal.ofReal b • q) :=
    iq.smul_measure ENNReal.ofReal_ne_top
  refine ⟨ia.add_measure ib, ?_⟩
  have hc : coeffGrid (a • g + b • h) (k-n) n =
      a * coeffGrid g (k-n) n + b * coeffGrid h (k-n) n := by
    simp only [coeffGrid_add, coeffGrid_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [coeffGrid, Nat.sub_add_cancel (show n ≤ k by omega)] at hc
  rw [hc, ep, eq, integral_add_measure ia ib, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul]

theorem raw_convex : Convex ℝ {g | ∃ p, Feasible g p} := by
  rintro g ⟨p,hp⟩ h ⟨q,hq⟩ a b ha hb hab
  exact ⟨_, feasible_mix hp hq ha hb hab⟩

theorem body_convex : Convex ℝ coefficientBody := raw_convex.closure

/-- This holds for any marked weight in the joint closure. -/
theorem scaled_joint_mem {μ t : ℝ} (ht : 1 ≤ t) (z : Coefficients × Weight)
    (hz : z ∈ closure (thresholdSet μ)) :
    scaleMass t z.1 ∈ coefficientBody := by
  have hc : Continuous (fun w : Coefficients × Weight => scaleMass t w.1) :=
    (continuous_scaleMass t).comp continuous_fst
  have hs : thresholdSet μ ⊆ {w | scaleMass t w.1 ∈ coefficientBody} := by
    rintro w ⟨p,_,hp⟩
    exact subset_closure (s := {g | ∃ q, Feasible g q}) ⟨_, feasible_scaleMass hp ht⟩
  have hclosed : IsClosed coefficientBody := isClosed_closure
  exact closure_minimal hs (hclosed.preimage hc) hz

theorem completedHull_subset : completedHull ⊆ coefficientBody := by
  refine closure_minimal (convexHull_min ?_ body_convex) isClosed_closure
  rintro g ⟨μ,_,t,ht,e,⟨b,_,hz⟩,rfl⟩
  exact scaled_joint_mem ht (e,b) hz

end ScalarHull
