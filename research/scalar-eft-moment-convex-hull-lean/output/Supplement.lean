import Solution
import ScalarHull.Positive

/-! # Individual clauses of Atlas 0102, independently of the reductio -/

noncomputable section
open ResearchAtlas.Atlas0102ScalarEftMomentConvexHull

namespace ScalarHull

/-- A single feasible point outside the full proposed closed convex hull. -/
theorem counterexample :
    ∃ (g : Coefficients) (p : MeasureTheory.Measure SpectralPoint),
      Feasible g p ∧ g ∉ completedHull :=
  counterexample_of_pos (optimalWeight_pos 2 (by norm_num))

/-- The exhaustion equality itself fails. -/
theorem exhaustion_fails : coefficientBody ≠ completedHull :=
  exhaustion_fails_of_pos (optimalWeight_pos 2 (by norm_num))

end ScalarHull
