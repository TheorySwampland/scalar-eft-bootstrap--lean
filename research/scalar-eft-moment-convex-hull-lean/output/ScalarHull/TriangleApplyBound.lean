import ScalarHull.PropagatorQuad

/-!
# Uniform bounds and fixed-level limits for corrected dispersive rows

Each fixed row is a finite linear combination of angular coefficients. The
absolute value bounds below keep the dependence on the correction at the
given level so that a row-average estimate suffices for the upper levels.
-/

noncomputable section
open Filter Finset PowerSeries
open scoped Topology

namespace ScalarHull

/-- Pointwise convergence of angular data gives convergence of each pole row. -/
theorem tendsto_pole {ι : Type*} {l : Filter ι} {h : ι → ℕ → ℝ} {u : ℕ → ℝ}
    (hh : ∀ a, Tendsto (fun i => h i a) l (𝓝 (u a))) (z : ℝ) (r n : ℕ) :
    Tendsto (fun i => pole z (h i) r n) l (𝓝 (pole z u r n)) := by
  unfold pole
  refine Tendsto.const_mul _ ((hh n).add ?_)
  exact tendsto_finsetSum _ fun a _ => (hh a).const_mul _

/-- An absolute bound for a pole in terms of bounds on individual Taylor coefficients. -/
theorem abs_pole_le {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1)
    {h w : ℕ → ℝ} {c : ℝ} (hh : ∀ a, |h a| ≤ w a * c) (r n : ℕ) :
    |pole z h r n| ≤
      (w n + ∑ a ∈ range (n+1), ((r+n-a).choose (n-a) : ℝ) * w a) * c := by
  rw [pole, abs_mul, abs_of_nonneg (pow_nonneg hz _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hz hz')).trans ?_
  rw [add_mul, sum_mul]
  refine (abs_add_le ..).trans (add_le_add (hh n) ?_)
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun a _ => ?_)
  rw [abs_mul, abs_mul, abs_mul, abs_neg_one_pow, mul_one,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (pow_nonneg hz _),
    mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hz hz')).trans (hh a))
    (Nat.cast_nonneg _)

namespace VS

/-- Taylor coefficient bound for a product of two half-point majorants. -/
def angularFactor (a : ℕ) : ℝ :=
  ∑ p ∈ antidiagonal a, (4 * 2^p.1 : ℝ) * 2^p.2

/-- Bound for one coefficient row after factoring out the summable mass weight
and the finite-cutoff correction. -/
def rowFactor (r n : ℕ) : ℝ :=
  angularFactor n + ∑ a ∈ range (n+1), ((r+n-a).choose (n-a) : ℝ) * angularFactor a

theorem rowFactor_nonneg (r n : ℕ) : 0 ≤ rowFactor r n := by
  have ha (a : ℕ) : 0 ≤ angularFactor a := sum_nonneg fun _ _ => by positivity
  exact add_nonneg (ha n) (sum_nonneg fun a _ => mul_nonneg (by positivity) (ha a))

private theorem coeff_product_bound {p : Polynomial ℝ} {q : PowerSeries ℝ} {y x e : ℝ}
    (hy : 0 < y) (hx : 0 ≤ x)
    (hp : ∀ a, |p.coeff a| ≤ 4 * 2^a * y^2 * x) (hq : ∀ a, |coeff a q| ≤ 2^a * e)
    (n : ℕ) :
    |(y⁻¹)^3 * coeff n ((p : PowerSeries ℝ) * q)| ≤ angularFactor n * (x / y * e) := by
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (y⁻¹)^3), coeff_mul]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by positivity)).trans ?_
  rw [mul_sum, angularFactor, sum_mul]
  refine sum_le_sum fun d _ => ?_
  rw [abs_mul, Polynomial.coeff_coe]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (hp d.1) (hq d.2) (abs_nonneg _) (by positivity)) (by positivity)).trans_eq ?_
  field_simp

/-- The bound used before taking the limit in the finite symmetric expansion. -/
theorem corrected_row_bound {p : Polynomial ℝ} {q : PowerSeries ℝ} {y x e : ℝ}
    (hy : 1 ≤ y) (hx : 0 ≤ x)
    (hp : ∀ a, |p.coeff a| ≤ 4 * 2^a * y^2 * x) (hq : ∀ a, |coeff a q| ≤ 2^a * e)
    (r n : ℕ) :
    |pole y⁻¹ (fun a => (y⁻¹)^3 * coeff a ((p : PowerSeries ℝ) * q)) r n| ≤
      rowFactor r n * (x / y) * e := by
  have hy' := zero_lt_one.trans_le hy
  rw [mul_assoc]
  exact abs_pole_le (inv_nonneg.mpr hy'.le) (inv_le_one_of_one_le₀ hy)
    (coeff_product_bound hy' hx hp hq) r n

/-- The correction tends to one coefficientwise, hence disappears in the limit
of any fixed angular residue. -/
theorem corrected_row_tendsto {q : ℕ → PowerSeries ℝ}
    (hq : ∀ a, Tendsto (fun K => coeff a (q K)) atTop (𝓝 (if a = 0 then (1:ℝ) else 0)))
    (y : ℝ) (p : Polynomial ℝ) (r n : ℕ) :
    Tendsto (fun K =>
      pole y⁻¹ (fun a => (y⁻¹)^3 * coeff a ((p : PowerSeries ℝ) * q K)) r n)
      atTop (𝓝 (pole y⁻¹ (fun a => (y⁻¹)^3 * p.coeff a) r n)) := by
  refine tendsto_pole (h := fun K a => (y⁻¹)^3 * coeff a ((p : PowerSeries ℝ) * q K))
    (fun a => Tendsto.const_mul _ ?_) _ _ _
  have ht : Tendsto (fun K => coeff a ((p : PowerSeries ℝ) * q K))
      atTop (𝓝 (coeff a ((p : PowerSeries ℝ) * 1))) := by
    simp only [coeff_mul]
    refine tendsto_finsetSum _ fun d _ => Tendsto.const_mul _ ?_
    rw [PowerSeries.coeff_one]
    exact hq d.2
  simpa only [mul_one, Polynomial.coeff_coe] using ht

end VS
end ScalarHull
