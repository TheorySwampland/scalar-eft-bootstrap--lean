import ScalarHull.Basic
import ScalarHull.Crossing
import ScalarHull.Face

/-! # The three-mass face in the forward coordinates

The defect vanishes at exactly the reciprocal masses 1, 1/2 and 1/3.
The second observable is 576 times the light weight on this face. Its
unnormalized polynomial is at least one on the marked interval [2/3,1].
-/

noncomputable section
open MeasureTheory ResearchAtlas.Atlas0102ScalarEftMomentConvexHull

namespace ScalarHull

def vanish (z : ℝ) : ℝ := ((z^2-1)*(4*z^2-1)*(9*z^2-1))^2

def mark (z : ℝ) : ℝ := ((4*z^2-1)*(9*z^2-1))^2

def forward (a : Grid) (k : ℕ) : ℝ := a (2*k+2) 0 / 2

def defect (a : Grid) : ℝ :=
  1296 * forward a 6 - 3528 * forward a 5 + 3409 * forward a 4 -
    1444 * forward a 3 + 294 * forward a 2 - 28 * forward a 1 + forward a 0

def marker (a : Grid) : ℝ :=
  1296 * forward a 4 - 936 * forward a 3 + 241 * forward a 2 -
    26 * forward a 1 + forward a 0

theorem mark_lower {z : ℝ} (hz : 2/3 ≤ z) : 1 ≤ mark z := by
  have hz2 : (4:ℝ)/9 ≤ z^2 := by nlinarith
  have h1 : 1 ≤ (4*z^2-1) * (9*z^2-1) := by nlinarith
  exact one_le_pow₀ h1

theorem forward_disp (m : Grid) (k : ℕ) : forward (disp m) k = m (2*k) 0 := by
  simp [forward, disp, pow_add, pow_mul]

theorem continuous_cell (i j : ℕ) : Continuous (fun m : Grid => m i j) :=
  (continuous_apply j).comp (continuous_apply i)

theorem continuous_disp : Continuous disp := by
  refine continuous_pi fun r => continuous_pi fun n => ?_
  unfold disp
  refine Continuous.add (continuous_cell (r-2) n) ?_
  change Continuous (fun a : Grid => ∑ i ∈ Finset.range (n+1),
    ((r+n-i).choose (n-i) : ℝ) * (-1 : ℝ) ^ (r+n-i) * a (r-2+(n-i)) i)
  refine continuous_finsetSum (Finset.range (n+1)) (f := fun i (a : Grid) =>
    ((r+n-i).choose (n-i) : ℝ) * (-1 : ℝ) ^ (r+n-i) * a (r-2+(n-i)) i) ?_
  intro i _
  exact continuous_const.mul (continuous_cell (r-2+(n-i)) i)

theorem continuous_forward (k : ℕ) : Continuous (fun a => forward a k) :=
  ((continuous_apply 0).comp (continuous_apply (2*k+2))).div_const 2

theorem continuous_defect : Continuous defect := by
  unfold defect forward
  fun_prop

theorem continuous_marker : Continuous marker := by
  unfold marker forward
  fun_prop

theorem defect_add (a b : Grid) : defect (a+b) = defect a + defect b := by
  simp only [defect, forward, Pi.add_apply]; ring

theorem marker_add (a b : Grid) : marker (a+b) = marker a + marker b := by
  simp only [marker, forward, Pi.add_apply]; ring

theorem defect_smul (t : ℝ) (a : Grid) : defect (t • a) = t * defect a := by
  simp only [defect, forward, Pi.smul_apply, smul_eq_mul]; ring

theorem marker_smul (t : ℝ) (a : Grid) : marker (t • a) = t * marker a := by
  simp only [marker, forward, Pi.smul_apply, smul_eq_mul]; ring

theorem forward_congr {a b : Grid} (h : ∀ r n, 2 ≤ r → a r n = b r n) :
    forward a = forward b := by
  funext k
  rw [forward, forward, h _ _ (by omega)]

theorem defect_congr {a b : Grid} (h : ∀ r n, 2 ≤ r → a r n = b r n) :
    defect a = defect b := by rw [defect, defect, forward_congr h]

theorem marker_congr {a b : Grid} (h : ∀ r n, 2 ≤ r → a r n = b r n) :
    marker a = marker b := by rw [marker, marker, forward_congr h]

/-- The two forward tests at an arbitrary three-point mixture. -/
theorem three_forward {a : Grid} {x y z : ℕ → ℝ}
    (h : ∀ r n, 2 ≤ r → a r n =
      pole 1 x r n + pole (1/2) y r n + pole (1/3) z r n) :
    defect a = 0 ∧ marker a = 576 * x 0 := by
  have hm (k : ℕ) :
      forward a k = x 0 + (1/2)^(2*k) * y 0 + (1/3)^(2*k) * z 0 := by
    rw [forward, h _ _ (by omega)]
    simp [pole, pow_add, pow_mul]
    ring
  constructor <;> norm_num [defect, marker, hm] <;> ring

section Integral
variable {p : Measure SpectralPoint}

/-- Integrability and the precise value, tracked together under linear combinations. -/
def IntegralValue (p : Measure SpectralPoint) (f : SpectralPoint → ℝ) (a : ℝ) : Prop :=
  Integrable f p ∧ a = ∫ x, f x ∂p

namespace IntegralValue
variable {f g : SpectralPoint → ℝ} {a b : ℝ}

theorem add (hf : IntegralValue p f a) (hg : IntegralValue p g b) :
    IntegralValue p (fun x => f x + g x) (a + b) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

theorem sub (hf : IntegralValue p f a) (hg : IntegralValue p g b) :
    IntegralValue p (fun x => f x - g x) (a - b) :=
  ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1, hf.2, hg.2]⟩

theorem mul (hf : IntegralValue p f a) (c : ℝ) :
    IntegralValue p (fun x => c * f x) (c * a) :=
  ⟨hf.1.const_mul c, by rw [integral_const_mul, hf.2]⟩

theorem nonneg (hf : IntegralValue p f a) (hn : ∀ x, 0 ≤ f x) : 0 ≤ a :=
  by rw [hf.2]; exact integral_nonneg hn

theorem mix {n : ℕ} (hw : Integrable (wave n) p) (d : ℕ) :
    IntegralValue p (fun x => invMass x ^ d * wave n x) (mixed p d n) :=
  ⟨integrable_mix_of_wave hw d, rfl⟩

theorem power [IsFiniteMeasure p] (d : ℕ) :
    IntegralValue p (fun x => invMass x ^ d) (mixed p d 0) := by
  have hw : Integrable (wave 0) p := by
    rw [show wave 0 = fun _ => 1 from funext wave_zero]
    exact integrable_const _
  simpa only [wave_zero, mul_one] using mix hw d

end IntegralValue

theorem defect_integral [IsFiniteMeasure p] :
    IntegralValue p (fun x => vanish (invMass x)) (defect (disp (mixed p))) := by
  have h := @IntegralValue.power p _
  have he (z : ℝ) : vanish z =
      1296*z^12 - 3528*z^10 + 3409*z^8 - 1444*z^6 + 294*z^4 - 28*z^2 + z^0 := by
    unfold vanish; ring
  simp only [defect, forward_disp, he]
  exact (((((((h 12).mul _).sub ((h 10).mul _)).add ((h 8).mul _)).sub
    ((h 6).mul _)).add ((h 4).mul _)).sub ((h 2).mul _)).add (h 0)

theorem marker_integral [IsFiniteMeasure p] :
    IntegralValue p (fun x => mark (invMass x)) (marker (disp (mixed p))) := by
  have h := @IntegralValue.power p _
  have he (z : ℝ) : mark z =
      1296*z^8 - 936*z^6 + 241*z^4 - 26*z^2 + z^0 := by unfold mark; ring
  simp only [marker, forward_disp, he]
  exact (((((h 8).mul _).sub ((h 6).mul _)).add ((h 4).mul _)).sub
    ((h 2).mul _)).add (h 0)

end Integral
end ScalarHull
