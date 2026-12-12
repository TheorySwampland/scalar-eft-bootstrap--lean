import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Draft of an alternative interpolation on a family of crossing lines

Uncompiled continuation material for the first construction in work/string.md.
The production argument uses the one-variable channel-pair decomposition in
ScalarHull.StringPair. This draft is independent of the production import graph.

For a+b+c=p write X=ab+bc+ca, Y=abc. Along a fixed value of b the Y-coordinate
is affine in X. The factor (a+i)(b+i)(c+i) is a linear polynomial in X there,
and at the node a=−j it coincides with its restriction to b=−j.

Compatible data of degree ≤ K on the K+1 lines b=−j admit a Newton extension
of total degree ≤ K. Only univariate polynomial operations are needed.
-/

noncomputable section
open Finset Polynomial
namespace ScalarHull.VS.Interp

section Ring
variable {A B : Type*} [CommRing A] [CommRing B]

/-- The X-coordinate at a=−j, with b unchanged. -/
def node (p b : A) (j : ℕ) : A := b * (p + j - b) - j * (p + j)

/-- Restriction of Y+iX+pi²+i³ to the line on which b is fixed. -/
def line (p b : A) (i : ℕ) : A[X] := C (b+i) * (X - C (node p b i))

/-- Restriction of the Newton sum with its first r terms. -/
def sectionPoly (p b : A) (q : ℕ → A[X]) (r : ℕ) : A[X] :=
  ∑ j ∈ range r, q j * ∏ i ∈ range j, line p b i

theorem node_diff (p b : A) (j i : ℕ) :
    node p b j - node p b i = ((i : A)-j)*(p+i+j-b) := by
  unfold node
  ring

theorem node_cross (p : A) (j i : ℕ) :
    node p (-j : A) i = node p (-i : A) j := by
  unfold node
  ring

theorem line_at_node (p b : A) (i j : ℕ) :
    (line p b i).eval (node p b j) = (line p (-j : A) i).eval (node p b j) := by
  simp only [line, node, eval_mul, eval_C, eval_sub, eval_X]
  ring

theorem section_at_node (p b : A) (q : ℕ → A[X]) (r j : ℕ) :
    (sectionPoly p b q r).eval (node p b j) =
      (sectionPoly p (-j : A) q r).eval (node p b j) := by
  simp only [sectionPoly, eval_finsetSum, eval_mul, eval_prod]
  refine sum_congr rfl fun k _ => congrArg (fun v => (q k).eval (node p b j) * v) ?_
  exact prod_congr rfl fun i _ => line_at_node p b i j

theorem section_map (f : A →+* B) (p b : A) (q : ℕ → A[X]) (r : ℕ) :
    (sectionPoly p b q r).map f = sectionPoly (f p) (f b) (fun j => (q j).map f) r := by
  simp only [sectionPoly, line, node, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_prod, Polynomial.map_sub, map_C, map_X, map_add, map_sub, map_mul,
    map_natCast]

theorem section_degree (p b : A) (q : ℕ → A[X]) {r K : ℕ}
    (hr : r ≤ K+1) (hq : ∀ j < r, (q j).natDegree ≤ K-j) :
    (sectionPoly p b q r).natDegree ≤ K := by
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  have hj' := mem_range.mp hj
  have ht : (∏ i ∈ range j, line p b i).natDegree ≤ j := by
    refine (natDegree_prod_le _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ range j, (1 : ℕ) :=
        sum_le_sum fun i _ => (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le _)
      _ = j := by simp
  exact (natDegree_mul_le_of_le (hq j hj') ht).trans (by omega)

theorem section_succ (p b : A) (q : ℕ → A[X]) (r : ℕ) (u : A[X]) :
    sectionPoly p b (fun j => if j < r then q j else u) (r+1) =
      sectionPoly p b q r + u * ∏ i ∈ range r, line p b i := by
  rw [sectionPoly, sum_range_succ, ite_eq_right (lt_irrefl r)]
  exact congrArg (· + u * ∏ i ∈ range r, line p b i)
    (sum_congr rfl fun j hj => by rw [ite_eq_left (mem_range.mp hj)])

end Ring

private theorem real_node_injective {p b : ℝ} (hp : 0 < p) (hb : b ≤ 0) :
    Function.Injective (node p b) := by
  intro j i he
  have h := node_diff p b j i
  rw [he, sub_self] at h
  have hp' : 0 < p+i+j-b := by
    have := Nat.cast_nonneg (α := ℝ) i
    have := Nat.cast_nonneg (α := ℝ) j
    linarith
  have : (i : ℝ) = j := sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right hp'.ne')
  exact_mod_cast this.symm

private theorem divide_roots (D : ℝ[X]) (f : ℕ → ℝ) (hf : Function.Injective f)
    (r : ℕ) (hz : ∀ i < r, D.eval (f i) = 0) :
    (∏ i ∈ range r, (X - C (f i))) ∣ D := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨q,hq⟩ := ih (fun i hi => hz i (by omega))
    have h := hz r (by omega)
    rw [hq, eval_mul, eval_prod] at h
    have hn : ∏ i ∈ range r, (X - C (f i)).eval (f r) ≠ 0 := by
      refine prod_ne_zero_iff.mpr fun i hi => ?_
      rw [eval_sub, eval_X, eval_C]
      exact sub_ne_zero.mpr (hf.ne (mem_range.mp hi).ne')
    have hq' : X - C (f r) ∣ q := dvd_iff_isRoot.mpr
      ((mul_eq_zero.mp h).resolve_left hn)
    rw [hq, prod_range_succ]
    exact mul_dvd_mul_left _ hq'

private theorem divide_lines {p : ℝ} (hp : 0 < p) (r K : ℕ) (D : ℝ[X])
    (hD : D.natDegree ≤ K) (hz : ∀ i < r, D.eval (node p (-r : ℝ) i) = 0) :
    ∃ u : ℝ[X], u.natDegree ≤ K-r ∧ u * ∏ i ∈ range r, line p (-r : ℝ) i = D := by
  let f := node p (-r : ℝ)
  let m := ∏ i ∈ range r, (X - C (f i))
  let s : ℝ := ∏ i ∈ range r, (-(r : ℝ)+i)
  have hs : s ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun i hi => ?_
    have : (i : ℝ) < r := by exact_mod_cast (mem_range.mp hi)
    linarith
  have he : (∏ i ∈ range r, line p (-r : ℝ) i) = C s * m := by
    simp only [line, prod_mul_distrib, s, m, f, map_prod]
  obtain ⟨q,hq⟩ : m ∣ D :=
    divide_roots D f (real_node_injective hp (by simp)) r hz
  have hqd : q.natDegree ≤ K-r := by
    by_cases hq0 : q = 0
    · simp [hq0]
    have hm : m ≠ 0 := (monic_prod_X_sub_C f (range r)).ne_zero
    have hmd : m.natDegree = r := by simp [m]
    rw [hq, natDegree_mul hm hq0, hmd] at hD
    omega
  refine ⟨C s⁻¹ * q, (natDegree_C_mul_le _ _).trans hqd, ?_⟩
  rw [he, mul_mul_mul_comm, ← C_mul, inv_mul_cancel₀ hs, C_1, one_mul, mul_comm q m, hq]

/-- Newton extension of compatible polynomial data assigned to the K+1 lines.
The bound on q ensures degree at most K on every affine section. -/
theorem exists_newton {p : ℝ} (hp : 0 < p) (K : ℕ) (D : ℕ → ℝ[X])
    (hd : ∀ j ≤ K, (D j).natDegree ≤ K)
    (hc : ∀ j ≤ K, ∀ i ≤ K, (D j).eval (node p (-j : ℝ) i) =
      (D i).eval (node p (-j : ℝ) i)) :
    ∃ q : ℕ → ℝ[X], (∀ j < K+1, (q j).natDegree ≤ K-j) ∧
      ∀ j < K+1, sectionPoly p (-j : ℝ) q (K+1) = D j := by
  suffices aux : ∀ r ≤ K+1, ∃ q : ℕ → ℝ[X], (∀ j < r, (q j).natDegree ≤ K-j) ∧
      ∀ j < r, sectionPoly p (-j : ℝ) q r = D j from aux _ le_rfl
  intro r hr
  induction r with
  | zero => exact ⟨fun _ => 0, by simp, by simp⟩
  | succ r ih =>
    obtain ⟨q,hq,hfit⟩ := ih (by omega)
    let F := D r - sectionPoly p (-r : ℝ) q r
    have hF : F.natDegree ≤ K :=
      (natDegree_sub_le _ _).trans
        (max_le (hd r (by omega)) (section_degree _ _ _ (by omega) hq))
    have hz : ∀ i < r, F.eval (node p (-r : ℝ) i) = 0 := by
      intro i hi
      unfold F
      rw [eval_sub, section_at_node, hfit i hi,
        hc r (by omega) i (by omega), sub_self]
    obtain ⟨u,hu,he⟩ := divide_lines hp r K F hF hz
    refine ⟨fun j => if j < r then q j else u, ?_, ?_⟩
    · intro j hj
      by_cases h : j < r
      · rw [ite_eq_left h]
        exact hq j h
      · rw [ite_eq_right h, show j = r by omega]
        exact hu
    · intro j hj
      rw [section_succ]
      rcases eq_or_lt_of_le (show j ≤ r by omega) with rfl | h
      · rw [he]
        exact add_sub_cancel _ _
      · have hz' : (∏ i ∈ range r, line p (-j : ℝ) i) = 0 := by
          apply prod_eq_zero (mem_range.mpr h)
          simp [line]
        rw [hfit j h, hz', mul_zero, add_zero]

end ScalarHull.VS.Interp
