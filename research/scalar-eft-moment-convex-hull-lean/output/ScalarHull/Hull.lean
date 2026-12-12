import ScalarHull.Compact
import ScalarHull.Scale

/-! # A uniform restriction on the entire completed hull

We transfer an inequality through the *joint* closure of the marked set
using a continuous penalty for the discrepancy of the marked weight.
The penalty vanishes on the optimal slice. Convexity and the outer closure
are used only after this step. No maximizer is selected.
-/
noncomputable section
open MeasureTheory ResearchAtlas.Atlas0102ScalarEftMomentConvexHull

namespace ScalarHull

/-- All generators in (F7), with no restrictions on the scaling or on which
point of an optimal slice is used. -/
def generators : Set Coefficients :=
  {g | ∃ μ : ℝ, 1 < μ ∧ ∃ factor : ℝ, 1 ≤ factor ∧
    ∃ e ∈ limitingMaximizers μ, g = scaleMass factor e}

def completedHull : Set Coefficients := closure (convexHull ℝ generators)

/-- When both thresholds stay low, the marked atom alone controls the marker. -/
theorem marker_raised {t : ℝ} (ht : 1 ≤ t) (hu : t ≤ 3/2)
    (b : Weight) (r : Measure SpectralPoint)
    [IsFiniteMeasure ((ENNReal.ofReal (b : ℝ) • Measure.dirac thresholdPoint + r).map
      (raisePoint ht))] :
    (b : ℝ) ≤ marker (disp (mixed ((ENNReal.ofReal (b : ℝ) • Measure.dirac thresholdPoint + r).map
      (raisePoint ht)))) := by
  let p := (ENNReal.ofReal (b : ℝ) • Measure.dirac thresholdPoint + r).map (raisePoint ht)
  let x := raisePoint ht thresholdPoint
  have hle : ENNReal.ofReal (b : ℝ) • Measure.dirac x ≤ p := by
    unfold p x
    rw [raised_measure]
    exact le_add_of_nonneg_right (by exact bot_le)
  have hi := marker_integral (p := p)
  rw [hi.2]
  refine le_trans ?_ (integral_mono_measure hle (ae_of_all p fun z => sq_nonneg _) hi.1)
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal b.property.1, smul_eq_mul]
  apply le_mul_of_one_le_right b.property.1
  apply mark_lower
  change (2:ℝ)/3 ≤ (t * 1)⁻¹
  rw [mul_one, le_inv_comm₀ (by norm_num) (by linarith)]
  norm_num
  exact hu

/-- Extension off a compact zero set. A single multiple of g suffices for each
positive tolerance, even if the estimates on individual entries have no common rate. -/
theorem compact_penalty {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hg0 : ∀ x ∈ K, 0 ≤ g x) (h : ∀ x ∈ K, g x = 0 → 0 ≤ f x)
    {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ K, -ε ≤ f x + L * g x := by
  let U : ℝ → Set X := fun c => {x | -ε < f x + c * max (g x) 0}
  have ho : ∀ c, IsOpen (U c) := fun _ =>
    isOpen_lt continuous_const (hf.add (continuous_const.mul (hg.max continuous_const)))
  have hm : Monotone U := by
    intro a b hab x hx
    change -ε < f x + a * max (g x) 0 at hx
    change -ε < f x + b * max (g x) 0
    exact lt_of_lt_of_le hx (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hab (le_max_right _ _)))
  have hc : K ⊆ ⋃ c, U c := by
    intro x hx
    rw [Set.mem_iUnion]
    rcases (hg0 x hx).eq_or_lt with hz | hz
    · refine ⟨0, ?_⟩
      change -ε < f x + 0 * _
      simpa only [zero_mul, add_zero] using (neg_lt_zero.mpr he).trans_le (h x hx hz.symm)
    · refine ⟨(-f x) / g x, ?_⟩
      change -ε < f x + (-f x) / g x * max (g x) 0
      rw [max_eq_left hz.le, div_mul_cancel₀ _ hz.ne', add_neg_cancel]
      exact neg_lt_zero.mpr he
  obtain ⟨c,hc'⟩ := hK.elim_directed_cover U ho hc hm.directed_le
  refine ⟨max c 0, le_max_right _ _, ?_⟩
  intro x hx
  have hl : -ε < f x + max c 0 * max (g x) 0 := hm (le_max_left c 0) (hc' hx)
  rw [max_eq_left (hg0 x hx)] at hl
  exact hl.le

theorem closed_far : IsClosed {m | Far m} := by
  simp only [Far, Set.ofPred_forall]
  exact isClosed_iInter fun d => isClosed_iInter fun n => isClosed_iInter fun _ =>
    isClosed_le (continuous_cell (d+1) n) (continuous_const.mul (continuous_cell d n))

/-- A bound for all high-threshold grids, at any fixed tolerance. -/
theorem far_penalty {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ m ∈ closure rawGrid, Far m →
      -ε ≤ test (disp m) + L * defect (disp m) := by
  obtain ⟨L,hL,hl⟩ := compact_penalty (compact_grid.inter_right closed_far)
    (continuous_test.comp continuous_disp) (continuous_defect.comp continuous_disp)
    (fun _ hm => grid_defect_nonneg hm.1)
    (fun _ hm h0 => grid_far_test hm.1 h0 hm.2) he
  exact ⟨L,hL,fun m hm hf => hl m ⟨hm,hf⟩⟩

/-- A linear inequality in coefficients, with the two penalties kept separate. -/
def score (K L : ℝ) (a : Grid) : ℝ := test a + K * marker a + L * defect a

theorem continuous_score (K L : ℝ) : Continuous (score K L) :=
  (continuous_test.add (continuous_const.mul continuous_marker)).add
    (continuous_const.mul continuous_defect)

theorem linear_score (K L : ℝ) : IsLinearMap ℝ (fun g => score K L (coeffGrid g)) := by
  constructor
  · intro g h
    simp only [coeffGrid_add, score, test_add, marker_add, defect_add]
    ring
  · intro c g
    simp only [coeffGrid_smul, score, test_smul, marker_smul, defect_smul, smul_eq_mul]
    ring

private theorem inequality_raw {μ t K L ε : ℝ} (hμ : 1 < μ) (ht : 1 ≤ t)
    (hb : 0 < optimalWeight 2) (hK : 0 ≤ K) (hL : 0 ≤ L) (he : 0 < ε)
    (hnear : ∀ m ∈ closure rawGrid, -(K * optimalWeight 2) ≤ test (disp m))
    (hfar : ∀ m ∈ closure rawGrid, Far m → -ε ≤ test (disp m) + L * defect (disp m))
    (z : Coefficients × Weight) (hz : z ∈ thresholdSet μ) :
    -ε ≤ score K L (coeffGrid (scaleMass t z.1)) + K * |optimalWeight μ - (z.2 : ℝ)| := by
  obtain ⟨r,hr,h⟩ := hz
  let p := (ENNReal.ofReal (z.2 : ℝ) • Measure.dirac thresholdPoint + r).map (raisePoint ht)
  have hp : Feasible (scaleMass t z.1) p := feasible_scaleMass h ht
  let : IsProbabilityMeasure p := ⟨hp.2.1⟩
  have hw := integrable_wave hp
  have hgrid : mixed p ∈ closure rawGrid := subset_closure ⟨_,p,hp,rfl⟩
  have hd := feasible_disp hp hw
  rw [score, test_congr hd, marker_congr hd, defect_congr hd]
  by_cases hf : 3/2 < t ∨ 3/2 < μ
  · have hh : Far (mixed p) := raised_far ht hμ hr z.2 hf hw
    linarith [hfar _ hgrid hh, mul_nonneg hK (grid_marker_nonneg hgrid),
      mul_nonneg hK (abs_nonneg (optimalWeight μ - (z.2 : ℝ)))]
  · have hf : t ≤ 3/2 ∧ μ ≤ 3/2 := ⟨le_of_not_gt (not_or.mp hf).1, le_of_not_gt (not_or.mp hf).2⟩
    have hm : (z.2 : ℝ) ≤ marker (disp (mixed p)) := marker_raised ht hf.1 z.2 r
    have hk := optimal_mono_of_pos (show μ ≤ 2 by linarith [hf.2]) hb
    have hv : optimalWeight 2 ≤ marker (disp (mixed p)) + |optimalWeight μ - (z.2 : ℝ)| := by
      linarith [le_abs_self (optimalWeight μ - (z.2 : ℝ))]
    linarith [hnear _ hgrid, mul_nonneg hL (grid_defect_nonneg hgrid),
      mul_le_mul_of_nonneg_left hv hK]

/-- One inequality survives the full marked joint closure and all mass scalings. -/
private theorem inequality_generator {K L ε : ℝ}
    (hb : 0 < optimalWeight 2) (hK : 0 ≤ K) (hL : 0 ≤ L) (he : 0 < ε)
    (hnear : ∀ m ∈ closure rawGrid, -(K * optimalWeight 2) ≤ test (disp m))
    (hfar : ∀ m ∈ closure rawGrid, Far m → -ε ≤ test (disp m) + L * defect (disp m))
    (g : Coefficients) (hg : g ∈ generators) :
    -ε ≤ score K L (coeffGrid g) := by
  obtain ⟨μ,hμ,t,ht,e,⟨b,heq,hcl⟩,rfl⟩ := hg
  let f : Coefficients × Weight → ℝ := fun z =>
    score K L (coeffGrid (scaleMass t z.1)) + K * |optimalWeight μ - (z.2 : ℝ)|
  have hc : Continuous f :=
    ((continuous_score _ _).comp (continuous_coeffGrid.comp
      ((continuous_scaleMass t).comp continuous_fst))).add
    (continuous_const.mul (continuous_const.sub (continuous_subtypeVal.comp continuous_snd)).abs)
  have hs : thresholdSet μ ⊆ {z | -ε ≤ f z} :=
    fun z hz => inequality_raw hμ ht hb hK hL he hnear hfar z hz
  have hl : -ε ≤ f (e,b) := closure_minimal hs (isClosed_le continuous_const hc) hcl
  simpa only [f, heq, sub_self, abs_zero, mul_zero, add_zero] using hl

/-- The restriction imposed by the conjectured generating family on its
three-mass face. Only positivity at the single threshold 2 is used. -/
theorem hull_sign (hb : 0 < optimalWeight 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ g ∈ completedHull, defect (coeffGrid g) = 0 →
      0 ≤ test (coeffGrid g) + K * marker (coeffGrid g) := by
  obtain ⟨M,hM⟩ := compact_grid.bddBelow_image (continuous_test.comp continuous_disp).continuousOn
  let K := |M| / optimalWeight 2
  have hK : 0 ≤ K := div_nonneg (abs_nonneg _) hb.le
  have hnear : ∀ m ∈ closure rawGrid, -(K * optimalWeight 2) ≤ test (disp m) := by
    intro m hm
    rw [show K * optimalWeight 2 = |M| from div_mul_cancel₀ _ hb.ne']
    exact (neg_abs_le M).trans (hM ⟨m,hm,rfl⟩)
  refine ⟨K,hK,?_⟩
  intro g hg hz
  by_contra! hneg
  let ε := -(test (coeffGrid g) + K * marker (coeffGrid g)) / 2
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨L,hL,hfar⟩ := far_penalty he
  have hs : generators ⊆ {a | -ε ≤ score K L (coeffGrid a)} :=
    fun a ha => inequality_generator hb hK hL he hnear hfar a ha
  have hco := convexHull_min hs (convex_halfSpace_ge (linear_score K L) (-ε))
  have hc := isClosed_le (continuous_const (y := -ε))
    ((continuous_score K L).comp continuous_coeffGrid)
  have hf : -ε ≤ score K L (coeffGrid g) := closure_minimal hco hc hg
  rw [score, hz, mul_zero, add_zero] at hf
  unfold ε at hf
  linarith

end ScalarHull
