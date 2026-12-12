import ScalarHull.StringDef

/-!
# Real majorants for the crossing correction

At the test point `u = 1/2`, the two denominator factors of each corrected
residue are positive. These majorants are indexed by the inclusive cutoff.
-/

noncomputable section
open Finset

namespace ScalarHull.VS

/-- Value of the finite residue correction at `u = 1/2`. -/
def corr (ℓ : ℝ) (K j : ℕ) : ℝ :=
  Z ℓ K j * ∏ i ∈ range (j+1), ((ℓ/2+(K-i : ℕ))⁻¹ * (5*ℓ/2+K+i)⁻¹)

theorem corr_nonneg {ℓ : ℝ} (hl : 0 < ℓ) (K j : ℕ) : 0 ≤ corr ℓ K j := by
  unfold corr Z
  have hp : 0 < ∏ i ∈ range j, (3*ℓ+K+i) := prod_pos fun _ _ => by positivity
  refine mul_nonneg ?_ (prod_nonneg fun _ _ => by positivity)
  positivity

end ScalarHull.VS
