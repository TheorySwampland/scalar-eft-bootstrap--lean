import ResearchAtlas.Atlas0102ScalarEftMomentConvexHull.Definition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Scalar EFT moments in the two monomial exponents

The indices of a grid are powers of s and u. The first two rows of a dispersive
grid are not constrained. No assertion here concerns a finite cutoff.
-/
noncomputable section

open MeasureTheory ResearchAtlas.Atlas0102ScalarEftMomentConvexHull

namespace ScalarHull

abbrev Grid := ℕ → ℕ → ℝ

/-- The complete crossing polynomial, in the coordinates s^r u^n. -/
def coeffGrid (g : Coefficients) : Grid := fun r n => crossingCoefficient g (r+n) n

/-- Contribution from a mass with reciprocal z and angular Taylor coefficients h. -/
def pole (z : ℝ) (h : ℕ → ℝ) (r n : ℕ) : ℝ :=
  z ^ (r - 2) * (h n + ∑ a ∈ Finset.range (n+1),
    ((r+n-a).choose (n-a) : ℝ) * (-1 : ℝ) ^ (r+n-a) * z^(n-a) * h a)

/-- Inverse mass squared. -/
def invMass (x : SpectralPoint) : ℝ := (x.2 : ℝ)⁻¹

/-- Physical spin. -/
def spin (x : SpectralPoint) : ℕ := 2 * (x.1 + 1)

/-- A nonnegative angular moment, with the mass power included. -/
def wave (n : ℕ) (x : SpectralPoint) : ℝ :=
  invMass x ^ n * legendreCoefficient (spin x) n

/-- Mixed moments with nonnegative exponents. -/
def mixed (p : Measure SpectralPoint) : Grid :=
  fun d n => ∫ x, invMass x ^ d * wave n x ∂p

/-- The linear projection to the signed moment equations. -/
def disp (m : Grid) (r n : ℕ) : ℝ :=
  m (r-2) n + ∑ a ∈ Finset.range (n+1),
    ((r+n-a).choose (n-a) : ℝ) * (-1 : ℝ) ^ (r+n-a) * m (r-2+(n-a)) a

end ScalarHull
