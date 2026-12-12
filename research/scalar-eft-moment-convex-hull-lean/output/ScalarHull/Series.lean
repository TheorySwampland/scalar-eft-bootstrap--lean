import ScalarHull.Core
import Mathlib.RingTheory.PowerSeries.Inverse

/-! # Formal crossing invariants

We expand first in s with coefficients in ℝ⟦u⟧. Inversion is expressed by a
multiplicative identity so no choice of inverse or convergence convention enters.
-/

noncomputable section
open PowerSeries
namespace ScalarHull

abbrev Series := PowerSeries (PowerSeries ℝ)

def seriesCoeff (f : Series) (r n : ℕ) : ℝ := coeff n (coeff r f)

def cst (a : ℝ) : Series := C (C a)

def sVar : Series := X

def uVar : Series := C X

def tVar : Series := -(sVar + uVar)

def quad : Series := sVar ^ 2 + uVar ^ 2 + (sVar + uVar) ^ 2

def cubic : Series := -(sVar * uVar * (sVar + uVar))

/-- Rational expressions in the two invariants, regular at the origin. -/
inductive SymSeries : Series → Prop where
  | const (a : ℝ) : SymSeries (cst a)
  | two : SymSeries quad
  | three : SymSeries cubic
  | add {f g : Series} : SymSeries f → SymSeries g → SymSeries (f + g)
  | mul {f g : Series} : SymSeries f → SymSeries g → SymSeries (f * g)
  | neg {f : Series} : SymSeries f → SymSeries (-f)
  | inv {f g : Series} : SymSeries f → f * g = 1 → SymSeries g

/-- Angular Taylor coefficients of a pair of distinct-channel propagators.
The parameters are masses squared and need not be distinct. -/
def residue (y m : ℝ) (n : ℕ) : ℝ :=
  (m⁻¹)^(n+1) + (-1 : ℝ)^n * ((m+y)⁻¹)^(n+1)

end ScalarHull
