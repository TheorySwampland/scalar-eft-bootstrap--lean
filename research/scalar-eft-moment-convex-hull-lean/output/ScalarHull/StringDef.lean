import ScalarHull.Propagator
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Polynomial residues and finite crossing corrections

The cutoff K is inclusive, so this file's K corresponds to K−1 in the notation
of work/string.md. The parameter ℓ is the inverse spacing of the mass levels.
-/

noncomputable section
open Finset
namespace ScalarHull.VS

/-- Mass squared of level j. -/
def mass (ℓ : ℝ) (j : ℕ) : ℝ := 1 + j / ℓ

theorem mass_ge_one {ℓ : ℝ} (hℓ : 0 < ℓ) (j : ℕ) : 1 ≤ mass ℓ j :=
  le_add_of_nonneg_right (by positivity)

theorem mass_pos {ℓ : ℝ} (hℓ : 0 < ℓ) (j : ℕ) : 0 < mass ℓ j :=
  zero_lt_one.trans_le (mass_ge_one hℓ j)

@[simp] theorem mass_zero (ℓ : ℝ) : mass ℓ 0 = 1 := by simp [mass]

/-- Common Pochhammer denominator before squaring. -/
def denom (ℓ : ℝ) (j : ℕ) : ℝ := ∏ i ∈ range j, ((1+3*ℓ)/2+i)

theorem denom_pos {ℓ : ℝ} (hℓ : 0 < ℓ) (j : ℕ) : 0 < denom ℓ j :=
  prod_pos fun _ _ => by positivity

@[simp] theorem denom_zero (ℓ : ℝ) : denom ℓ 0 = 1 := by simp [denom]

section Polynomial
open Polynomial

/-- The residue of the crossing series before multiplication by the quadratic invariant. -/
def R (ℓ : ℝ) (j : ℕ) : ℝ[X] :=
  ((∏ i ∈ range j, (C ((1+ℓ)/2+i) + C ℓ * X)) * C (denom ℓ j)⁻¹)^2

/-- Residue after multiplication by the quadratic invariant. -/
def H (ℓ : ℝ) (j : ℕ) : ℝ[X] :=
  2 * (C (mass ℓ j)^2 + C (mass ℓ j)*X + X^2) * R ℓ j

@[simp] theorem R_zero (ℓ : ℝ) : R ℓ 0 = 1 := by simp [R]

theorem eval_R (ℓ : ℝ) (j : ℕ) (u : ℝ) :
    (R ℓ j).eval u = ((∏ i ∈ range j, ((1+ℓ)/2+i+ℓ*u)) * (denom ℓ j)⁻¹)^2 := by
  simp only [R, eval_pow, eval_mul, eval_prod, eval_add, eval_C, eval_X]

theorem eval_H (ℓ : ℝ) (j : ℕ) (u : ℝ) :
    (H ℓ j).eval u = 2 * (mass ℓ j ^ 2 + mass ℓ j * u + u^2) * (R ℓ j).eval u := by
  simp only [H, eval_pow, eval_mul, eval_add, eval_C, eval_X, eval_ofNat]

end Polynomial

/-- Normalization of the finite residue correction. -/
def Z (ℓ : ℝ) (K j : ℕ) : ℝ :=
  ((K : ℝ)+1)^2 * (∏ i ∈ range j, (3*ℓ+K+i)) * (K.descFactorial j : ℝ)

open PowerSeries

/-- The finite residue correction, a product of j+1 pairs of geometric series. -/
def E (ℓ : ℝ) (K j : ℕ) : PowerSeries ℝ :=
  C (Z ℓ K j) * ∏ i ∈ range (j+1),
    (geomLine ℓ (ℓ+(K-i : ℕ))⁻¹ * geomLine (-ℓ) (2*ℓ+K+i)⁻¹)

/-- Rational crossing interpolant, retaining the levels 0 through K. -/
def finiteSeries (ℓ : ℝ) (K : ℕ) : Series :=
  ∑ j ∈ range (K+1), C ((R ℓ j : PowerSeries ℝ) * E ℓ K j) *
    (gs (mass ℓ j) + gt (mass ℓ j))

end ScalarHull.VS
