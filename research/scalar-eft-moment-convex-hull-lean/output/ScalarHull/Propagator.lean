import ScalarHull.Series
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Formal propagators and their dispersive rows

The outer variable is `s` and the inner one is `u`.  Two geometric series give the
expansion of the third channel `t = -s-u`.  All identities hold coefficientwise.
The exponent `3` in `seriesCoeff_pole` converts a residue to the normalization in
(F3).  The two crossed propagators in `pair` may have coincident masses.
-/

noncomputable section
open PowerSeries
namespace ScalarHull

section Geometric

variable {R : Type*} [CommRing R]

/-- The formal series `b / (1 - k b X)`, with no division in the coefficient ring. -/
def geomLine (k b : R) : PowerSeries R :=
  C b * rescale (k * b) (mk 1)

theorem geomLine_spec (k : R) {a b : R} (h : a * b = 1) :
    (C a - C k * X) * geomLine k b = 1 := by
  have hgeom := congrArg (rescale (k * b)) (mk_one_mul_one_sub_eq_one R)
  rw [map_mul, map_sub, map_one, rescale_X] at hgeom
  have hden : (C a - C k * X) * C b = 1 - C (k * b) * X := by
    rw [sub_mul, ← map_mul, h, map_one, map_mul]
    ring
  rw [geomLine, ← mul_assoc, hden, mul_comm]
  exact hgeom

theorem coeff_geomLine (k b : R) (n : ℕ) :
    coeff n (geomLine k b) = k ^ n * b ^ (n+1) := by
  rw [geomLine, coeff_C_mul, coeff_rescale, coeff_mk, Pi.one_apply, mul_one, mul_pow, pow_succ]
  ring

/-- The negative binomial expansion obtained by rescaling the geometric series. -/
theorem coeff_geomLine_pow (k b : R) (r n : ℕ) :
    coeff n (geomLine k b ^ (r+1)) =
      ((r+n).choose n : R) * k ^ n * b ^ (r+n+1) := by
  rw [geomLine, mul_pow, ← map_pow, ← map_pow, mk_one_pow_eq_mk_choose_add,
    coeff_C_mul, coeff_rescale, coeff_mk, Nat.choose_symm_add, mul_pow,
    show r + n + 1 = r + 1 + n by omega, pow_add b]
  ring

end Geometric

/-- `(y-s)⁻¹`. -/
def gs (y : ℝ) : Series := geomLine 1 (C y⁻¹)

/-- `(y-u)⁻¹`. -/
def gu (y : ℝ) : Series := C (geomLine 1 y⁻¹)

/-- `(y-t)⁻¹`, with `t = -s-u`. -/
def gt (y : ℝ) : Series := geomLine (-1) (geomLine (-1) y⁻¹)

/-- Scalar exchange summed over the three channels. -/
def single (y : ℝ) : Series := gs y + gu y + gt y

/-- All six ordered pairs of distinct channels. -/
def pair (y m : ℝ) : Series :=
  (gs y * gu m + gt y * gu m) + (gs m * gu y + gt m * gu y) +
    gs y * gt m + gs m * gt y

theorem gs_spec {y : ℝ} (hy : 0 < y) : (cst y - sVar) * gs y = 1 := by
  have h : (C y : PowerSeries ℝ) * C y⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hy.ne', map_one]
  simpa only [cst, sVar, gs, map_one, one_mul] using geomLine_spec 1 h

theorem gu_spec {y : ℝ} (hy : 0 < y) : (cst y - uVar) * gu y = 1 := by
  have h : (C y - X) * geomLine 1 y⁻¹ = 1 := by
    simpa only [map_one, one_mul] using geomLine_spec 1 (mul_inv_cancel₀ hy.ne')
  rw [cst, uVar, gu, ← map_sub, ← map_mul, h, map_one]

theorem geomLine_neg_spec {y : ℝ} (hy : 0 < y) :
    (C y + X) * geomLine (-1) y⁻¹ = 1 := by
  simpa only [map_neg, map_one, neg_one_mul, sub_neg_eq_add] using
    geomLine_spec (-1) (mul_inv_cancel₀ hy.ne')

theorem gt_spec {y : ℝ} (hy : 0 < y) : (cst y - tVar) * gt y = 1 := by
  rw [show cst y - tVar = C (C y + X) - C (-1) * X by
    simp only [cst, tVar, sVar, uVar, map_add, map_neg, map_one]
    ring]
  exact geomLine_spec (-1) (geomLine_neg_spec hy)

theorem coeff_gs (y : ℝ) (r : ℕ) :
    coeff r (gs y) = C ((y⁻¹)^(r+1)) := by
  rw [gs, coeff_geomLine, one_pow, one_mul, map_pow]

theorem coeff_gt (y : ℝ) (r n : ℕ) :
    coeff n (coeff r (gt y)) =
      ((r+n).choose n : ℝ) * (-1 : ℝ)^(r+n) * (y⁻¹)^(r+n+1) := by
  rw [gt, coeff_geomLine, show (-1 : PowerSeries ℝ) = C (-1) by simp,
    ← map_pow, coeff_C_mul, coeff_geomLine_pow, pow_add (-1 : ℝ)]
  ring

/-- Multiply an arbitrary angular residue by the two propagators that depend on `s`. -/
theorem seriesCoeff_pole (y : ℝ) (H : PowerSeries ℝ) (r n : ℕ) (hr : 2 ≤ r) :
    seriesCoeff (C H * (gs y + gt y)) r n =
      pole y⁻¹ (fun a => (y⁻¹)^3 * coeff a H) r n := by
  rw [seriesCoeff, coeff_C_mul, map_add, mul_add, map_add, coeff_gs, coeff_mul_C,
    coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, pole, mul_add, Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · rw [show r + 1 = (r - 2) + 3 by omega, pow_add]
    ring
  · apply Finset.sum_congr rfl
    intro a ha
    have ha' := Finset.mem_range.mp ha
    change coeff a H * coeff (n - a) (coeff r (gt y)) = _
    rw [coeff_gt, ← show r + (n-a) = r+n-a by omega,
      show r + (n-a) + 1 = (r-2) + 3 + (n-a) by omega,
      pow_add (y⁻¹) (r-2+3), pow_add (y⁻¹) (r-2)]
    ring

theorem seriesCoeff_single {y : ℝ} (_hy : 0 < y) (r n : ℕ) (hr : 2 ≤ r) :
    seriesCoeff (single y) r n =
      pole y⁻¹ (fun a => if a = 0 then (y⁻¹)^3 else 0) r n := by
  have hp := seriesCoeff_pole y 1 r n hr
  have hq : (fun a => (y⁻¹)^3 * coeff a (1 : PowerSeries ℝ)) =
      (fun a => if a = 0 then (y⁻¹)^3 else 0) := by
    funext a
    simp [coeff_one]
  rw [map_one, one_mul, hq] at hp
  have hr' : r ≠ 0 := by omega
  rw [← hp]
  simp only [single, seriesCoeff, gu, map_add, coeff_C_of_ne_zero hr', add_zero]

private theorem split_frac {R : Type*} [CommRing R] {a b f g h : R}
    (ha : a * f = 1) (hb : b * g = 1) (hab : (a+b) * h = 1) :
    f * g = h * (f + g) := by
  linear_combination (h*g) * ha + (h*f) * hb - (f*g) * hab

theorem gs_mul_gt {y m : ℝ} (hy : 0 < y) (hm : 0 < m) :
    gs y * gt m = C (geomLine (-1) ((m+y)⁻¹)) * (gs y + gt m) := by
  apply split_frac (gs_spec hy) (gt_spec hm)
  have he : (cst y - sVar) + (cst m - tVar) = C (C (m+y) + X) := by
    simp only [cst, sVar, uVar, tVar, map_add]
    ring
  rw [he, ← map_mul, geomLine_neg_spec (add_pos hm hy), map_one]

/-- The angular residue at `s=y` in the six-term sum with masses `y,m`. -/
def residueSeries (y m : ℝ) : PowerSeries ℝ :=
  geomLine 1 m⁻¹ + geomLine (-1) ((m+y)⁻¹)

theorem coeff_residueSeries (y m : ℝ) (n : ℕ) :
    coeff n (residueSeries y m) = residue y m n := by
  rw [residueSeries, map_add, coeff_geomLine, coeff_geomLine, one_pow, one_mul, residue]

/-- The partial fraction decomposition has no distinct-mass hypothesis. -/
theorem pair_eq {y m : ℝ} (hy : 0 < y) (hm : 0 < m) :
    pair y m = C (residueSeries y m) * (gs y + gt y) +
      C (residueSeries m y) * (gs m + gt m) := by
  rw [pair, gs_mul_gt hy hm, gs_mul_gt hm hy]
  simp only [residueSeries, gu, map_add, add_comm y m]
  ring

theorem seriesCoeff_pair {y m : ℝ} (hy : 0 < y) (hm : 0 < m) (r n : ℕ) (hr : 2 ≤ r) :
    seriesCoeff (pair y m) r n =
      pole y⁻¹ (fun a => (y⁻¹)^3 * residue y m a) r n +
      pole m⁻¹ (fun a => (m⁻¹)^3 * residue m y a) r n := by
  rw [pair_eq hy hm, seriesCoeff, map_add, map_add]
  change seriesCoeff _ r n + seriesCoeff _ r n = _
  rw [seriesCoeff_pole y _ r n hr, seriesCoeff_pole m _ r n hr]
  simp only [coeff_residueSeries]

end ScalarHull
