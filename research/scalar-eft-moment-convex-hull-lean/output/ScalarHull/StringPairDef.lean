import ScalarHull.StringDef

/-!
# Nodes and weights for a finite expansion by channel pairs

For level `j` use the angular variable `x = b (3ℓ+j-b)`, where `b = ℓ(1-u)`.
The pole `b = -k` and its reflection have the same node.  The weight contains
the Lagrange denominator and the normalization of the pair of propagators.
-/

noncomputable section
open Finset
namespace ScalarHull.VS

def pairNode (ℓ : ℝ) (j k : ℕ) : ℝ := -((k : ℝ) * (3*ℓ+j+k))

def pairValue (ℓ : ℝ) (j k : ℕ) : ℝ :=
  ((∏ i ∈ range j, ((1+3*ℓ)/2+k+i)) * (denom ℓ j)⁻¹)^2

def pairWeight (ℓ : ℝ) (K j k : ℕ) : ℝ :=
  if K ≤ j+k then
    (Z ℓ K j * pairValue ℓ j k /
      ∏ i ∈ (Icc (K-j) K).erase k, (pairNode ℓ j k - pairNode ℓ j i)) /
      (ℓ * (3*ℓ+j+2*k))
  else 0

end ScalarHull.VS
