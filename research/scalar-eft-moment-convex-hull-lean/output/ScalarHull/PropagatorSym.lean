import ScalarHull.Propagator

/-!
# Crossing symmetry of one- and two-propagator exchanges

Clearing the channel denominators produces polynomials in the quadratic and
cubic invariants.  A common numerator handles repeated and distinct masses.
-/

noncomputable section
open PowerSeries
namespace ScalarHull

private def halfQuad : Series := sVar ^ 2 + sVar * uVar + uVar ^ 2

private theorem sym_halfQuad : SymSeries halfQuad := by
  have hh : cst (1/2) * 2 = 1 := by
    have hh' : (1 / 2 : ℝ) * 2 = 1 := by norm_num
    simpa only [cst, map_mul, map_ofNat, map_one] using congrArg cst hh'
  have he : cst (1/2) * quad = halfQuad := by
    rw [show quad = 2 * halfQuad by unfold quad halfQuad; ring, ← mul_assoc, hh, one_mul]
  rw [← he]
  exact .mul (.const _) .two

private def den (y : ℝ) : Series :=
  (cst y - sVar) * (cst y - uVar) * (cst y - tVar)

private theorem sym_den (y : ℝ) : SymSeries (den y) := by
  rw [show den y = cst y * cst y * cst y + -(cst y * halfQuad) + -cubic by
    unfold den tVar halfQuad cubic
    ring]
  exact .add (.add (.mul (.mul (.const _) (.const _)) (.const _))
    (.neg (.mul (.const _) sym_halfQuad))) (.neg .three)

private theorem den_inv {y : ℝ} (hy : 0 < y) : den y * (gs y * gu y * gt y) = 1 := by
  rw [den, mul_mul_mul_comm, gt_spec hy, mul_one, mul_mul_mul_comm, gs_spec hy, gu_spec hy, one_mul]

private theorem den_gs {y : ℝ} (hy : 0 < y) :
    den y * gs y = (cst y - uVar) * (cst y - tVar) := by
  unfold den
  linear_combination ((cst y - uVar) * (cst y - tVar)) * gs_spec hy

private theorem den_gu {y : ℝ} (hy : 0 < y) :
    den y * gu y = (cst y - sVar) * (cst y - tVar) := by
  unfold den
  linear_combination ((cst y - sVar) * (cst y - tVar)) * gu_spec hy

private theorem den_gt {y : ℝ} (hy : 0 < y) :
    den y * gt y = (cst y - sVar) * (cst y - uVar) := by
  rw [den, mul_assoc _ _ (gt y), gt_spec hy, mul_one]

private theorem sym_clear {d b f : Series} (hd : SymSeries d) (hb : d * b = 1)
    (hf : SymSeries (d * f)) : SymSeries f := by
  have h := SymSeries.mul hf (SymSeries.inv hd hb)
  rwa [mul_comm d f, mul_assoc, hb, mul_one] at h

/-- The crossing-symmetric scalar subtraction at a single mass. -/
theorem sym_single {y : ℝ} (hy : 0 < y) : SymSeries (single y) := by
  apply sym_clear (sym_den y) (den_inv hy)
  rw [show den y * single y = cst 3 * (cst y * cst y) + -halfQuad by
    rw [single, mul_add, mul_add, den_gs hy, den_gu hy, den_gt hy]
    simp only [tVar, halfQuad, cst, map_ofNat]
    ring]
  exact .add (.mul (.const _) (.mul (.const _) (.const _))) (.neg sym_halfQuad)

private theorem den_mul {d e f g a b : Series} (hf : d * f = a) (hg : e * g = b) :
    d * e * (f * g) = a * b := by
  rw [mul_mul_mul_comm, hf, hg]

private theorem pair_numerator {y m : ℝ} (hy : 0 < y) (hm : 0 < m) :
    den y * den m * pair y m =
      cst 6 * (cst y * cst y) * (cst m * cst m) +
      -((cst y * cst y + cst m * cst m + cst y * cst m) * quad) +
      -(cst 3 * (cst y + cst m) * cubic) := by
  simp only [pair, mul_add]
  rw [den_mul (den_gs hy) (den_gu hm), den_mul (den_gt hy) (den_gu hm),
    mul_comm (gs m) (gu y), mul_comm (gt m) (gu y),
    den_mul (den_gu hy) (den_gs hm), den_mul (den_gu hy) (den_gt hm),
    den_mul (den_gs hy) (den_gt hm), mul_comm (gs m) (gt y),
    den_mul (den_gt hy) (den_gs hm)]
  simp only [quad, cubic, tVar, cst, map_ofNat]
  ring

/-- Crossing symmetry for a six-term exchange, including the case `y = m`. -/
theorem sym_pair {y m : ℝ} (hy : 0 < y) (hm : 0 < m) : SymSeries (pair y m) := by
  have hi : den y * den m * ((gs y * gu y * gt y) * (gs m * gu m * gt m)) = 1 := by
    rw [mul_mul_mul_comm, den_inv hy, den_inv hm, one_mul]
  apply sym_clear (.mul (sym_den y) (sym_den m)) hi
  rw [pair_numerator hy hm]
  have sy := SymSeries.const y
  have sm := SymSeries.const m
  exact .add (.add (.mul (.mul (.const _) (.mul sy sy)) (.mul sm sm))
      (.neg (.mul (.add (.add (.mul sy sy) (.mul sm sm)) (.mul sy sm)) .two)))
    (.neg (.mul (.mul (.const _) (.add sy sm)) .three))

end ScalarHull
