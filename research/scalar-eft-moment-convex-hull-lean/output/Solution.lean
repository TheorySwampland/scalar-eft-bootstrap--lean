import ResearchAtlas.Atlas0102ScalarEftMomentConvexHull.Definition
import ScalarHull.Witness

namespace ResearchAtlas.Atlas0102ScalarEftMomentConvexHull.Refutation

/-- Negation of (CH-M-rem), using precisely the same spectral measure class and completion
as the affirmative challenge. The proposed counterexample targets convex-hull exhaustion. -/
theorem not_scalar_moment_hull_exhaustion : ¬ MomentHullConjecture := by
  intro h
  exact ScalarHull.exhaustion_fails_of_pos (h.1 2 (by norm_num)) h.2

end ResearchAtlas.Atlas0102ScalarEftMomentConvexHull.Refutation
