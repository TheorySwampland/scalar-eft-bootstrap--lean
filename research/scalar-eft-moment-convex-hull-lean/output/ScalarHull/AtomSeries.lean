import ScalarHull.Atom

/-!
# Countably many masses and a marked threshold

First realize every spin row by one measure, then add the measures.
The nonnegativity of the waves makes row summability sufficient for
absolute integrability on the whole spectrum.
-/
noncomputable section

open MeasureTheory ResearchAtlas.Atlas0102ScalarEftMomentConvexHull

namespace ScalarHull

/-- Combine countably many spectra, preserving any common mass lower bound. -/
theorem atom_series (y : ℕ → ℝ) (h : Grid) (hy : ∀ j, 1 ≤ y j)
    (hsp : ∀ j, Spectrum (y j)⁻¹ (h j)) (hs : ∀ n, Summable fun j => h j n) :
    ∃ p : Measure SpectralPoint, (∀ n, Integrable (wave n) p) ∧
      (∀ d n, HasSum (fun j => ((y j)⁻¹)^d * h j n) (mixed p d n)) ∧
      p Set.univ = ENNReal.ofReal (∑' j, h j 0) ∧
      ∀ μ : ℝ, (∀ j, μ ≤ y j) → p {x | (x.2 : ℝ) < μ} = 0 := by
  have ha (j : ℕ) : ∃ p : Measure SpectralPoint, (∀ n, Integrable (wave n) p) ∧
      (∀ d n, mixed p d n = ((y j)⁻¹)^d * h j n) ∧
      p {x | (x.2 : ℝ) ≠ y j} = 0 ∧ p Set.univ = ENNReal.ofReal (h j 0) := by
    obtain ⟨w, hw, hwave⟩ := hsp j
    exact atom_exists (hy j) w (h j) hw hwave
  choose p hp using ha
  have hi (n : ℕ) : Integrable (wave n) (Measure.sum p) := by
    refine integrable_sum_measure (fun j => (hp j).1 n) ?_
    have hnorm (x : SpectralPoint) : ‖wave n x‖ = wave n x :=
      Real.norm_of_nonneg (wave_nonneg n x)
    have he (j : ℕ) : (∫ x, ‖wave n x‖ ∂p j) = h j n := by
      simpa only [hnorm, mixed, pow_zero, one_mul] using (hp j).2.1 0 n
    simp only [he]
    exact hs n
  refine ⟨Measure.sum p, hi, ?_, ?_, ?_⟩
  · intro d n
    exact (hasSum_integral_measure (integrable_mix_of_wave (hi n) d)).congr_fun
      (fun j => ((hp j).2.1 d n).symm)
  · rw [Measure.sum_apply_of_countable,
      ENNReal.ofReal_tsum_of_nonneg (fun j => (hsp j).zero_nonneg) (hs 0)]
    exact tsum_congr fun j => (hp j).2.2.2
  · intro μ hμ
    rw [Measure.sum_apply_eq_zero]
    intro j
    refine measure_mono_null ?_ (hp j).2.2.1
    intro x hx
    exact (lt_of_lt_of_le hx (hμ j)).ne

/-- Realize level zero by the explicit marked atom in (F5). Only the remaining
levels need spin expansions, and they all lie above the given lower bound. -/
theorem marked_atom_series (μ b : ℝ) (y : ℕ → ℝ) (h : Grid)
    (hμ : 1 ≤ μ) (hb : 0 ≤ b) (hy₀ : y 0 = 1) (hy : ∀ j, μ ≤ y (j+1))
    (h₀ : ∀ n, h 0 n = b * legendreCoefficient 2 n)
    (hsp : ∀ j, Spectrum (y (j+1))⁻¹ (h (j+1))) (hs : ∀ n, Summable fun j => h j n) :
    ∃ r : Measure SpectralPoint, r {x | (x.2 : ℝ) < μ} = 0 ∧
      let p := ENNReal.ofReal b • Measure.dirac thresholdPoint + r
      (∀ n, Integrable (wave n) p) ∧
      (∀ d n, HasSum (fun j => ((y j)⁻¹)^d * h j n) (mixed p d n)) ∧
      p Set.univ = ENNReal.ofReal (∑' j, h j 0) := by
  obtain ⟨r, hi, hm, hu, hr⟩ :=
    atom_series (fun j => y (j+1)) (fun j => h (j+1)) (fun j => hμ.trans (hy j))
      hsp (fun n => (summable_nat_add_iff 1).mpr (hs n))
  let q := ENNReal.ofReal b • Measure.dirac thresholdPoint
  have hq (n : ℕ) : Integrable (wave n) q :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨r, hr μ hy, fun n => (hq n).add_measure (hi n), ?_, ?_⟩
  · intro d n
    have head : mixed q d n = ((y 0)⁻¹)^d * h 0 n := by
      unfold mixed q
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hb]
      simp [wave, invMass, spin, thresholdPoint, hy₀, h₀]
    change HasSum _ (mixed (q + r) d n)
    rw [mixed, integral_add_measure (integrable_mix_of_wave (hq n) d)
      (integrable_mix_of_wave (hi n) d)]
    change HasSum _ (mixed q d n + mixed r d n)
    rw [head]
    exact HasSum.zero_add (f := fun j => ((y j)⁻¹)^d * h j n) (hm d n)
  · have hzero : h 0 0 = b := by simp [h₀, legendreCoefficient_eq_choose]
    have htail : 0 ≤ ∑' j, h (j+1) 0 := tsum_nonneg fun j => (hsp j).zero_nonneg
    rw [add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one, hu, (hs 0).tsum_eq_zero_add, hzero, ENNReal.ofReal_add hb htail]

/-- The mixed moments can be summed before or after forming each signed
dispersion equation. The order-dependent inner sum is finite. -/
theorem hasSum_pole_of_mixed {y : ℕ → ℝ} {h m : Grid}
    (hm : ∀ d n, HasSum (fun j => ((y j)⁻¹)^d * h j n) (m d n)) (r n : ℕ) :
    HasSum (fun j => pole (y j)⁻¹ (h j) r n) (disp m r n) := by
  let c : ℕ → ℝ := fun a => ((r+n-a).choose (n-a) : ℝ) * (-1 : ℝ)^(r+n-a)
  have hs := hasSum_sum (s := Finset.range (n+1))
    (f := fun a j => c a * (((y j)⁻¹)^(r-2+(n-a)) * h j a))
    (a := fun a => c a * m (r-2+(n-a)) a)
    (fun a _ => (hm (r-2+(n-a)) a).mul_left (c a))
  refine ((hm (r-2) n).add hs).congr_fun ?_
  intro j
  rw [pole, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [c, pow_add]
  ring

end ScalarHull
