import ScalarHull.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Analysis.SpecialFunctions.Jacobi.Legendre
import TauCeti.RingTheory.Polynomial.ShiftedLegendre.Rodrigues
import TauCeti.RingTheory.Polynomial.ShiftedLegendre.Linearization

/-! # Legendre polynomials in the normalization of the angular kernel

Tau Ceti uses the integer shifted polynomial at `(1-x)/2`. All constants in
the linearization formula below are the rational coefficients from Tau Ceti.
-/

noncomputable section
open Polynomial Finset ResearchAtlas.Atlas0102ScalarEftMomentConvexHull
namespace ScalarHull

/-- Ordinary Legendre polynomial of degree `j`, normalized to take the value one at one. -/
def leg (j : ℕ) (x : ℝ) : ℝ :=
  ((shiftedLegendre j).map (Int.castRingHom ℝ)).eval ((1-x)/2)

@[simp] theorem leg_zero (x : ℝ) : leg 0 x = 1 := by
  simp [leg]

@[simp] theorem leg_one (x : ℝ) : leg 1 x = x := by
  simp [leg, shiftedLegendre_one]
  ring

@[simp] theorem leg_eval_one (j : ℕ) : leg j 1 = 1 := by
  simp [leg, ← coeff_zero_eq_eval_zero, coeff_map, coeff_shiftedLegendre]

/-- Bonnet's recurrence in the unshifted variable. -/
theorem leg_recurrence (n : ℕ) (x : ℝ) :
    ((n : ℝ) + 2) * leg (n + 2) x =
      (2 * (n : ℝ) + 3) * x * leg (n + 1) x - ((n : ℝ) + 1) * leg n x := by
  simpa only [leg, eval₂_eq_eval_map, show (1 : ℝ) - 2 * ((1-x)/2) = x by ring] using
    TauCeti.shiftedLegendre_eval₂_succ_succ n ((1-x)/2)

theorem leg_two (x : ℝ) : leg 2 x = (3*x^2 - 1)/2 := by
  have h := leg_recurrence 0 x
  norm_num only [Nat.zero_add, Nat.cast_zero, zero_add, mul_zero, leg_one, leg_zero] at h
  linarith

/-- Nonnegative Ferrers–Adams coefficient, including its natural cast to the reals. -/
theorem legLin_nonneg (m n r : ℕ) : 0 ≤ (TauCeti.legendreLinearizationCoeff m n r : ℝ) := by
  rw [TauCeti.legendreLinearizationCoeff_def]
  positivity

/-- Product expansion with the same angular argument for both factors. -/
theorem leg_mul_leg (m n : ℕ) (x : ℝ) :
    leg m x * leg n x = ∑ r ∈ Finset.range (min m n + 1),
      (TauCeti.legendreLinearizationCoeff m n r : ℝ) * leg (m+n-2*r) x :=
  TauCeti.legP_mul_legP m n x

/-! ## Finite positive partial-wave expansions

We track both a degree bound and the parity of the expansion. The latter
is needed when projecting spectral data onto even spins. Multiplication
uses the Ferrers–Adams formula, so none of the intermediate coefficients
can introduce a negative spectral weight.
-/

/-- A finite nonnegative combination of Legendre polynomials through degree `k`,
all with the parity of `k`. -/
def LegPositive (k : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ c : ℕ → ℝ, (∀ j, 0 ≤ c j) ∧ (∀ j, j % 2 ≠ k % 2 → c j = 0) ∧
    (∀ x, f x = ∑ j ∈ range (k+1), c j * leg j x)

variable {k l : ℕ} {f g : ℝ → ℝ}

theorem legPositive_zero (k : ℕ) : LegPositive k (fun _ => 0) :=
  ⟨fun _ => 0, fun _ => le_rfl, fun _ _ => rfl, fun _ => by simp⟩

theorem legPositive_leg (k : ℕ) : LegPositive k (leg k) := by
  refine ⟨fun j => if j = k then 1 else 0, ?_, ?_, ?_⟩
  · intro j
    dsimp only
    split <;> norm_num
  · intro j hj
    exact ite_eq_right (show j ≠ k by omega)
  · intro x
    simp [ite_mul]

theorem LegPositive.mono (hf : LegPositive k f) (hk : k ≤ l) (hp : k % 2 = l % 2) :
    LegPositive l f := by
  obtain ⟨c, hc, hpar, hx⟩ := hf
  refine ⟨fun j => if j ≤ k then c j else 0, ?_, ?_, ?_⟩
  · intro j
    dsimp only
    split
    · exact hc j
    · exact le_rfl
  · intro j hj
    simp [hpar j (by omega)]
  · intro x
    rw [hx]
    calc
      _ = ∑ j ∈ range (k+1), (if j ≤ k then c j else 0) * leg j x := by
        exact sum_congr rfl fun j hj => by rw [ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hj))]
      _ = _ := by
        refine sum_subset (range_mono (Nat.succ_le_succ hk)) ?_
        intro j _ hj
        simp [show ¬j ≤ k by simpa [mem_range, Nat.lt_succ_iff] using hj]

theorem LegPositive.smul (hf : LegPositive k f) {a : ℝ} (ha : 0 ≤ a) :
    LegPositive k (fun x => a * f x) := by
  obtain ⟨c, hc, hpar, hx⟩ := hf
  refine ⟨fun j => a * c j, fun j => mul_nonneg ha (hc j), ?_, ?_⟩
  · intro j hj
    simp only [hpar j hj, mul_zero]
  · intro x
    simp only [hx, mul_sum, mul_assoc]

theorem LegPositive.add (hf : LegPositive k f) (hg : LegPositive k g) :
    LegPositive k (fun x => f x + g x) := by
  obtain ⟨a, ha, hpa, hxa⟩ := hf
  obtain ⟨b, hb, hpb, hxb⟩ := hg
  refine ⟨fun j => a j + b j, fun j => add_nonneg (ha j) (hb j), ?_, ?_⟩
  · intro j hj
    simp only [hpa j hj, hpb j hj, add_zero]
  · intro x
    simp only [hxa, hxb, add_mul, sum_add_distrib]

theorem LegPositive.sum {ι : Type*} {s : Finset ι} {F : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, LegPositive k (F i)) : LegPositive k (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using legPositive_zero k
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem legPositive_product (m n : ℕ) :
    LegPositive (m+n) (fun x => leg m x * leg n x) := by
  simp only [leg_mul_leg]
  apply LegPositive.sum
  intro r hr
  have hr' := Nat.le_of_lt_succ (mem_range.mp hr)
  exact ((legPositive_leg (m+n-2*r)).mono (Nat.sub_le _ _) (by omega)).smul
    (legLin_nonneg m n r)

theorem LegPositive.mul (hf : LegPositive k f) (hg : LegPositive l g) :
    LegPositive (k+l) (fun x => f x * g x) := by
  obtain ⟨a, ha, hpa, hxa⟩ := hf
  obtain ⟨b, hb, hpb, hxb⟩ := hg
  have hfg : (fun x => f x * g x) = fun x =>
      ∑ i ∈ range (k+1), ∑ j ∈ range (l+1), (a i * b j) * (leg i x * leg j x) := by
    funext x
    rw [hxa, hxb, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
  rw [hfg]
  apply LegPositive.sum
  intro i hi
  apply LegPositive.sum
  intro j hj
  by_cases hpi : i % 2 = k % 2
  · by_cases hpj : j % 2 = l % 2
    · have hi' := mem_range.mp hi
      have hj' := mem_range.mp hj
      exact ((legPositive_product i j).mono (by omega : i+j ≤ k+l) (by omega)).smul
        (mul_nonneg (ha i) (hb j))
    · simp only [hpb j hpj, mul_zero, zero_mul]
      exact legPositive_zero _
  · simp only [hpa i hpi, zero_mul]
    exact legPositive_zero _

/-- Ordinary monomials have nonnegative Legendre expansions of matching parity. -/
theorem legPositive_pow (k : ℕ) : LegPositive k (fun x => x^k) := by
  induction k with
  | zero =>
    have h0 : leg 0 = fun _ => 1 := funext leg_zero
    simpa only [pow_zero, h0] using legPositive_leg 0
  | succ k ih =>
    simpa only [pow_succ, leg_one] using ih.mul (legPositive_leg 1)

/-! ## The full angular-moment identity of a Legendre expansion

Evaluation at `1 + 2 a x` converts `P_j` into the polynomial with coefficients
`a^n v_{j,n}`. Matching coefficients gives simultaneous identities for a single
nonnegative family of even-spin weights. This finite building block can be
summed against an infinite sequence of positive residue coefficients.
-/

/-- The polynomial in the expansion variable `x` given by `P_j(1+2 a x)`. -/
def angularPoly (j : ℕ) (a : ℝ) : ℝ[X] :=
  ((shiftedLegendre j).map (Int.castRingHom ℝ)).comp (C (-a) * X)

theorem angularPoly_eval (j : ℕ) (a x : ℝ) :
    (angularPoly j a).eval x = leg j (1 + 2*(a*x)) := by
  rw [angularPoly, leg, eval_comp, eval_mul, eval_C, eval_X]
  congr 1
  ring

/-- Coefficients of the shifted polynomial, including the vanishing tail `j < n`. -/
theorem angularPoly_coeff (j n : ℕ) (a : ℝ) :
    (angularPoly j a).coeff n = a^n * legendreCoefficient j n := by
  rw [angularPoly, comp_C_mul_X_coeff, coeff_map, coeff_shiftedLegendre,
    Nat.choose_symm_add, legendreCoefficient_eq_choose]
  simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  calc
    _ = ((-1 : ℝ) * (-a))^n * ((j.choose n : ℝ) * (j+n).choose n) := by
      rw [mul_pow]
      ring
    _ = _ := by simp


/-- Coefficients of a positive expansion extended by zero beyond its degree. -/
def LegPositive.weight (hf : LegPositive k f) (j : ℕ) : ℝ :=
  if j ≤ k then hf.choose j else 0

theorem LegPositive.weight_nonneg (hf : LegPositive k f) (j : ℕ) : 0 ≤ hf.weight j := by
  unfold LegPositive.weight
  split
  · exact hf.choose_spec.1 j
  · exact le_rfl

theorem LegPositive.weight_zero (hf : LegPositive k f) {j : ℕ} (hj : k < j) :
    hf.weight j = 0 := by
  rw [LegPositive.weight, ite_eq_right (not_le_of_gt hj)]

theorem LegPositive.weight_parity (hf : LegPositive k f) {j : ℕ} (hj : j % 2 ≠ k % 2) :
    hf.weight j = 0 := by
  simp [LegPositive.weight, hf.choose_spec.2.1 j hj]

theorem LegPositive.expand (hf : LegPositive k f) (x : ℝ) :
    f x = ∑ j ∈ range (k+1), hf.weight j * leg j x := by
  rw [hf.choose_spec.2.2 x]
  exact sum_congr rfl fun j hj => by
    rw [LegPositive.weight, ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hj))]

private theorem LegPositive.expand_two (hf : LegPositive 2 f) (x : ℝ) :
    f x = hf.weight 0 + hf.weight 2 * ((3*x^2 - 1)/2) := by
  have h₁ : hf.weight 1 = 0 := hf.weight_parity (by decide)
  simpa only [sum_range_succ, sum_range_zero, zero_add, h₁, zero_mul, add_zero, leg_zero,
    mul_one, leg_two] using hf.expand x

/-- Extraction of the marked spin-two weight from a quadratic residue. -/
theorem LegPositive.spin_two (hf : LegPositive 2 f) :
    hf.weight 2 = 2/3 * (f 1 - f 0) := by
  rw [hf.expand_two 1, hf.expand_two 0]
  ring

/-- Scalar removed from a quadratic residue. -/
theorem LegPositive.scalar (hf : LegPositive 2 f) :
    hf.weight 0 = (f 1 + 2*f 0)/3 := by
  rw [hf.expand_two 1, hf.expand_two 0]
  ring

/-- Expansion under an arbitrary affine substitution, in the normalization of (F2). -/
theorem LegPositive.coeff_hasSum (hf : LegPositive k f) (p : ℝ[X]) (a : ℝ)
    (hp : ∀ x, p.eval x = f (1 + 2 * (a*x))) (n : ℕ) :
    HasSum (fun j => hf.weight j * (a^n * legendreCoefficient j n)) (p.coeff n) := by
  have h : p = ∑ j ∈ range (k+1), C (hf.weight j) * angularPoly j a := by
    refine Polynomial.funext fun x => ?_
    simp only [hp, hf.expand, eval_finsetSum, eval_mul, eval_C, angularPoly_eval]
  rw [h, finsetSum_coeff]
  simp only [coeff_C_mul, angularPoly_coeff]
  refine hasSum_sum_of_ne_finset_zero ?_
  intro j hj
  have hj' : k < j := by simpa [mem_range] using hj
  rw [hf.weight_zero hj', zero_mul]

/-- Remove the zero odd-spin subsequence without changing the sum. -/
theorem LegPositive.even_hasSum (hf : LegPositive k f) (hk : k % 2 = 0)
    (p : ℝ[X]) (a : ℝ) (hp : ∀ x, p.eval x = f (1 + 2 * (a*x))) (n : ℕ) :
    HasSum (fun j => hf.weight (2*j) * (a^n * legendreCoefficient (2*j) n)) (p.coeff n) := by
  have hi : Function.Injective (fun j : ℕ => 2 * j) := fun _ _ h => by dsimp at h; omega
  refine (hi.hasSum_iff (f := fun j => hf.weight j * (a^n * legendreCoefficient j n)) ?_).mpr
    (hf.coeff_hasSum p a hp n)
  intro j hj
  have hpar : j % 2 ≠ k % 2 := by
    intro h
    exact hj ⟨j/2, by dsimp; omega⟩
  rw [hf.weight_parity hpar, zero_mul]

/-- Weight of spin `2*j` in the Legendre expansion of `x^(2*k)`. -/
def evenCoeff (k j : ℕ) : ℝ := (legPositive_pow (2*k)).weight (2*j)

theorem evenCoeff_nonneg (k j : ℕ) : 0 ≤ evenCoeff k j :=
  (legPositive_pow (2*k)).weight_nonneg (2*j)

theorem evenCoeff_zero {k j : ℕ} (h : k < j) : evenCoeff k j = 0 :=
  (legPositive_pow (2*k)).weight_zero (by omega : 2*k < 2*j)

/-- Exact moment identity at every Taylor order for the same even-spin expansion. -/
theorem evenCoeff_hasSum (k n : ℕ) :
    HasSum (fun j => evenCoeff k j * legendreCoefficient (2*j) n)
      (((2*k).choose n : ℝ) * 2^n) := by
  let p : ℝ[X] := ((1 + X) ^ (2*k) : ℝ[X]).comp (C 2 * X)
  have hp : ∀ x : ℝ, p.eval x = (1 + 2 * (1*x))^(2*k) := by
    intro x
    simp only [p, eval_comp, eval_mul, eval_C, eval_X, eval_pow, eval_add, eval_one, one_mul]
  have h := (legPositive_pow (2*k)).even_hasSum (by omega) p 1 hp n
  simpa only [p, comp_C_mul_X_coeff, coeff_one_add_X_pow, one_pow, one_mul, evenCoeff] using h

/-- Every monomial block has total mass one before deleting the scalar. -/
theorem evenCoeff_hasSum_one (k : ℕ) : HasSum (evenCoeff k) 1 := by
  simpa [legendreCoefficient_eq_choose] using evenCoeff_hasSum k 0

/-- The highest spin of each block is present. In particular the square
block supplies positive spin two even after scalar subtraction. -/
theorem evenCoeff_self_pos (k : ℕ) : 0 < evenCoeff k k := by
  have hs : HasSum (fun j => evenCoeff k j * legendreCoefficient (2*j) (2*k))
      (evenCoeff k k * legendreCoefficient (2*k) (2*k)) := by
    apply hasSum_single k
    intro j hj
    rcases lt_or_gt_of_ne hj with hj | hj
    · rw [legendreCoefficient, ite_eq_right (by omega), mul_zero]
    · rw [evenCoeff_zero hj, zero_mul]
  have he := hs.unique (evenCoeff_hasSum k (2*k))
  rw [Nat.choose_self, Nat.cast_one, one_mul] at he
  by_contra! h
  exact (not_le_of_gt (show (0 : ℝ) < 2^(2*k) by positivity))
    (he ▸ mul_nonpos_of_nonpos_of_nonneg h (legendreCoefficient_nonneg _ _))

end ScalarHull
