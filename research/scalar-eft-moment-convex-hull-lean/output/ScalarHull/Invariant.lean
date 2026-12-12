import ScalarHull.Crossing
import ScalarHull.Series

/-!
# Crossing coefficients of formal invariant expressions

Agreement through a fixed total degree can be checked on finite expressions in
the two invariants. To treat an inverse, a single correction by its constant
coefficient raises the degree of agreement by one. Thus the proof works inside
the iterated power series ring without using convergence of numerical series.
-/

noncomputable section

open ResearchAtlas.Atlas0102ScalarEftMomentConvexHull

namespace ScalarHull

/-- A finite sum of constant multiples of monomials in the two invariants. -/
private inductive InvPoly : Series → Prop where
  | term (c : ℝ) (i j : ℕ) : InvPoly (cst c * (quad ^ i * cubic ^ j))
  | add {f g : Series} : InvPoly f → InvPoly g → InvPoly (f + g)

private theorem InvPoly.const (c : ℝ) : InvPoly (cst c) := by
  simpa using InvPoly.term c 0 0

private theorem InvPoly.one : InvPoly 1 := by
  simpa [cst] using InvPoly.const 1

private theorem InvPoly.mul {f g : Series} (hf : InvPoly f) (hg : InvPoly g) :
    InvPoly (f * g) := by
  induction hf with
  | add _ _ ih ik =>
    rw [add_mul]
    exact ih.add ik
  | term c i j =>
    induction hg with
    | add _ _ ih ik =>
      rw [mul_add]
      exact ih.add ik
    | term e k l =>
      have heq : (cst c * (quad ^ i * cubic ^ j)) * (cst e * (quad ^ k * cubic ^ l)) =
          cst (c * e) * (quad ^ (i + k) * cubic ^ (j + l)) := by
        simp only [cst, map_mul, pow_add]
        ring
      rw [heq]
      exact InvPoly.term _ _ _

private theorem InvPoly.neg {f : Series} (hf : InvPoly f) : InvPoly (-f) := by
  simpa [cst] using (InvPoly.const (-1)).mul hf

/-- Agreement on all monomials of total degree strictly below d. -/
private def Agree (d : ℕ) (f g : Series) : Prop :=
  ∀ r n, r + n < d → seriesCoeff f r n = seriesCoeff g r n

private theorem Agree.refl (d : ℕ) (f : Series) : Agree d f f :=
  fun _ _ _ => rfl

private theorem Agree.add {d : ℕ} {f g p q : Series} (hf : Agree d f p) (hg : Agree d g q) :
    Agree d (f + g) (p + q) := by
  intro r n h
  simp only [seriesCoeff, map_add]
  exact congrArg₂ (· + ·) (hf r n h) (hg r n h)

private theorem Agree.neg {d : ℕ} {f p : Series} (hf : Agree d f p) :
    Agree d (-f) (-p) := by
  intro r n h
  simp only [seriesCoeff, map_neg]
  exact congrArg Neg.neg (hf r n h)

/-- A factor vanishing to order d-e only requires the other factor through order e-1. -/
private theorem Agree.mul_of {d e : ℕ} {f g p q : Series} (hf : Agree d f p)
    (hg : Agree e g q) (h0 : ∀ i j, i + j + e < d → seriesCoeff f i j = 0) :
    Agree d (f * g) (p * q) := by
  intro r n h
  simp only [seriesCoeff, PowerSeries.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.mem_antidiagonal] at ha hb
  change seriesCoeff f a.1 b.1 * seriesCoeff g a.2 b.2 =
    seriesCoeff p a.1 b.1 * seriesCoeff q a.2 b.2
  rw [← hf a.1 b.1 (by omega)]
  by_cases he : a.2 + b.2 < e
  · rw [hg a.2 b.2 he]
  · rw [h0 a.1 b.1 (by omega), zero_mul, zero_mul]

private theorem Agree.mul {d : ℕ} {f g p q : Series} (hf : Agree d f p) (hg : Agree d g q) :
    Agree d (f * g) (p * q) :=
  hf.mul_of hg (by intros; omega)

private def Approximable (f : Series) : Prop :=
  ∀ d, ∃ p, InvPoly p ∧ Agree d f p

private theorem InvPoly.approx {f : Series} (hf : InvPoly f) : Approximable f :=
  fun d => ⟨f, hf, Agree.refl d f⟩

private theorem Approximable.inv {f g : Series} (hf : Approximable f) (hfg : f * g = 1) :
    Approximable g := by
  let a := seriesCoeff f 0 0
  let b := seriesCoeff g 0 0
  have hab : b * a = 1 := by
    have h := congrArg (fun p => seriesCoeff p 0 0) hfg
    rw [mul_comm]
    simpa [seriesCoeff, a, b] using h
  have hc : cst b * cst a = 1 := by
    simp only [cst, ← map_mul, hab, map_one]
  have hexp : cst b * (1 + (cst a + -f) * g) = g := by
    rw [add_mul, neg_mul, hfg, add_comm (cst a * g), ← add_assoc, add_neg_cancel, zero_add,
      ← mul_assoc, hc, one_mul]
  intro d
  induction d with
  | zero => exact ⟨1, InvPoly.one, by intro r n h; omega⟩
  | succ d ih =>
    obtain ⟨p, hp, hp'⟩ := hf (d + 1)
    obtain ⟨q, hq, hq'⟩ := ih
    have hz : ∀ i j, i + j + d < d + 1 → seriesCoeff (cst a + -f) i j = 0 := by
      intro i j hij
      obtain rfl : i = 0 := by omega
      obtain rfl : j = 0 := by omega
      simp [seriesCoeff, cst, a]
    have ht := ((Agree.refl (d+1) (cst a)).add hp'.neg).mul_of hq' hz
    refine ⟨_, (InvPoly.const b).mul (InvPoly.one.add (((InvPoly.const a).add hp.neg).mul hq)), ?_⟩
    have h := (Agree.refl (d+1) (cst b)).mul ((Agree.refl (d+1) 1).add ht)
    rw [hexp] at h
    exact h

private theorem SymSeries.approx {f : Series} (hf : SymSeries f) : Approximable f := by
  induction hf with
  | const a => exact (InvPoly.const a).approx
  | two => exact InvPoly.approx (by simpa [cst] using InvPoly.term 1 1 0)
  | three => exact InvPoly.approx (by simpa [cst] using InvPoly.term 1 0 1)
  | add _ _ ih ik =>
    intro d
    obtain ⟨p, hp, hp'⟩ := ih d
    obtain ⟨q, hq, hq'⟩ := ik d
    exact ⟨p + q, hp.add hq, hp'.add hq'⟩
  | mul _ _ ih ik =>
    intro d
    obtain ⟨p, hp, hp'⟩ := ih d
    obtain ⟨q, hq, hq'⟩ := ik d
    exact ⟨p * q, hp.mul hq, hp'.mul hq'⟩
  | neg _ ih =>
    intro d
    obtain ⟨p, hp, hp'⟩ := ih d
    exact ⟨-p, hp.neg, hp'.neg⟩
  | inv _ hfg ih => exact ih.inv hfg

open Polynomial

/-- A homogeneous formal expression together with the polynomial at s = 1. -/
private def SliceAt (f : Series) (d : ℕ) (p : ℝ[X]) : Prop :=
  (∀ r n, seriesCoeff f r n = if r+n = d then p.coeff n else 0) ∧
  ∀ n, d < n → p.coeff n = 0

private theorem SliceAt.one : SliceAt 1 0 1 := by
  constructor
  · intro r n
    cases r <;> cases n <;> simp [seriesCoeff]
  · intro n hn
    rw [Polynomial.coeff_one, ite_eq_right (Nat.ne_of_gt hn)]

private theorem SliceAt.add {d : ℕ} {f g : Series} {p q : ℝ[X]}
    (hf : SliceAt f d p) (hg : SliceAt g d q) : SliceAt (f+g) d (p+q) := by
  constructor
  · intro r n
    rw [show seriesCoeff (f+g) r n = seriesCoeff f r n + seriesCoeff g r n by
          simp only [seriesCoeff, map_add], hf.1, hg.1, coeff_add]
    split <;> simp
  · intro n hn
    rw [coeff_add, hf.2 n hn, hg.2 n hn, add_zero]

private theorem SliceAt.neg {d : ℕ} {f : Series} {p : ℝ[X]} (hf : SliceAt f d p) :
    SliceAt (-f) d (-p) := by
  constructor
  · intro r n
    rw [show seriesCoeff (-f) r n = -seriesCoeff f r n by
          simp only [seriesCoeff, map_neg], hf.1, coeff_neg]
    split <;> simp
  · intro n hn
    rw [coeff_neg, hf.2 n hn, neg_zero]

private theorem SliceAt.leftS {d : ℕ} {f : Series} {p : ℝ[X]} (hf : SliceAt f d p) :
    SliceAt (sVar * f) (d+1) p := by
  constructor
  · intro r n
    cases r with
    | zero =>
      simp only [seriesCoeff, sVar, PowerSeries.coeff_zero_X_mul, map_zero]
      split
      · exact (hf.2 n (by omega)).symm
      · rfl
    | succ r =>
      rw [show seriesCoeff (sVar * f) (r + 1) n = seriesCoeff f r n by
            simp only [seriesCoeff, sVar, PowerSeries.coeff_succ_X_mul], hf.1]
      simp [Nat.succ_add]
  · exact fun n hn => hf.2 n (by omega)

private theorem SliceAt.leftU {d : ℕ} {f : Series} {p : ℝ[X]} (hf : SliceAt f d p) :
    SliceAt (uVar * f) (d+1) (X * p) := by
  constructor
  · intro r n
    cases n with
    | zero =>
      simp only [seriesCoeff, uVar, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul,
        coeff_X_mul_zero, ite_self]
    | succ n =>
      rw [show seriesCoeff (uVar * f) r (n + 1) = seriesCoeff f r n by
            simp only [seriesCoeff, uVar, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul],
        hf.1, coeff_X_mul]
      simp [← Nat.add_assoc]
  · intro n hn
    cases n with
    | zero => omega
    | succ n => rw [coeff_X_mul, hf.2 n (by omega)]

private theorem SliceAt.leftSU {d : ℕ} {f : Series} {p : ℝ[X]} (hf : SliceAt f d p) :
    SliceAt ((sVar + uVar) * f) (d+1) ((1+X) * p) := by
  rw [add_mul, add_mul, one_mul]
  exact hf.leftS.add hf.leftU

private theorem SliceAt.leftQuad {d : ℕ} {f : Series} {p : ℝ[X]} (hf : SliceAt f d p) :
    SliceAt (quad * f) (d+2) ((1 + X^2 + (1+X)^2) * p) := by
  have h := (hf.leftS.leftS.add hf.leftU.leftU).add hf.leftSU.leftSU
  unfold quad
  convert h using 1 <;> ring

private theorem SliceAt.leftCubic {d : ℕ} {f : Series} {p : ℝ[X]} (hf : SliceAt f d p) :
    SliceAt (cubic * f) (d+3) ((-(X * (1+X))) * p) := by
  unfold cubic
  rw [neg_mul, mul_assoc, mul_assoc, neg_mul, mul_assoc]
  exact hf.leftSU.leftU.leftS.neg

private theorem pure_monomial (i j : ℕ) :
    SliceAt (quad ^ i * cubic ^ j) (2*i + 3*j)
      ((1 + X^2 + (1+X)^2)^i * (-(X * (1+X)))^j) := by
  induction i with
  | zero =>
    simp only [pow_zero, one_mul, mul_zero, zero_add]
    induction j with
    | zero => simpa using SliceAt.one
    | succ j ih =>
      rw [pow_succ', pow_succ' (-(X * (1+X)) : ℝ[X]), Nat.mul_succ]
      exact ih.leftCubic
  | succ i ih =>
    rw [pow_succ', pow_succ' (1 + X^2 + (1+X)^2 : ℝ[X]), mul_assoc, mul_assoc,
      show 2*(i+1)+3*j = 2*i+3*j+2 by omega]
    exact ih.leftQuad

private def singleCoord (c : ℝ) (i j : ℕ) : Coefficients :=
  fun t => if t.1 = (i,j) then c else 0

private theorem coeff_singleCoord (c : ℝ) (i j r n : ℕ) (h : 2 ≤ r+n) :
    coeffGrid (singleCoord c i j) r n =
      seriesCoeff (cst c * (quad ^ i * cubic ^ j)) r n := by
  rw [show seriesCoeff (cst c * (quad ^ i * cubic ^ j)) r n =
      c * seriesCoeff (quad ^ i * cubic ^ j) r n by
        simp only [seriesCoeff, cst, PowerSeries.coeff_C_mul], (pure_monomial i j).1]
  simp only [coeffGrid, crossingCoefficient]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · by_cases hij : 2*i + 3*j = r+n
      · simp [singleCoord, hij, h]
      · simp [hij, Ne.symm hij]
    · intro b _ hb
      split
      · simp [singleCoord, hb]
      · rfl
    · intro hj
      rw [Finset.mem_range] at hj
      exact dite_eq_right (by omega)
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    split
    · simp [singleCoord, ha]
    · rfl
  · intro hi
    rw [Finset.mem_range] at hi
    refine Finset.sum_eq_zero fun b _ => ?_
    exact dite_eq_right (by omega)

private theorem InvPoly.exists_coefficients {f : Series} (h : InvPoly f) :
    ∃ g : Coefficients, ∀ r n, 2 ≤ r+n → coeffGrid g r n = seriesCoeff f r n := by
  induction h with
  | term c i j => exact ⟨singleCoord c i j, coeff_singleCoord c i j⟩
  | add _ _ ih ik =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := ik
    refine ⟨a+b, fun r n h => ?_⟩
    simp only [coeffGrid_add, Pi.add_apply, ha r n h, hb r n h, seriesCoeff, map_add]

/-- Each homogeneous degree can use its own finite expression. The coefficient
at (i,j) is read only from the expression chosen for degree 2i+3j. -/
theorem exists_coefficients_of_degree {f : Series}
    (h : ∀ k, ∃ g : Coefficients, ∀ r n, 2 ≤ r+n → r+n = k →
      coeffGrid g r n = seriesCoeff f r n) :
    ∃ g : Coefficients, ∀ r n, 2 ≤ r+n → coeffGrid g r n = seriesCoeff f r n := by
  choose g hg using h
  refine ⟨fun t => g (2*t.1.1 + 3*t.1.2) t, fun r n hn => ?_⟩
  rw [← hg (r+n) r n hn rfl]
  simp only [coeffGrid, crossingCoefficient]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split
  · next hij => simp only [hij.1]
  · rfl

/-- All terms of degree at least two agree with (F1), including the two rows
not used in the dispersion equations. -/
theorem SymSeries.exists_coefficients_total {f : Series} (h : SymSeries f) :
    ∃ g : Coefficients, ∀ r n, 2 ≤ r+n → coeffGrid g r n = seriesCoeff f r n := by
  apply exists_coefficients_of_degree
  intro k
  obtain ⟨p, hp, hp'⟩ := h.approx (k + 1)
  obtain ⟨g, hg⟩ := hp.exists_coefficients
  exact ⟨g, fun r n hn hk => (hg r n hn).trans (hp' r n (by omega)).symm⟩

/-- Restrict the same coefficient vector to the rows required in (F3). -/
theorem SymSeries.exists_coefficients {f : Series} (h : SymSeries f) :
    ∃ g : Coefficients, ∀ r n, 2 ≤ r → coeffGrid g r n = seriesCoeff f r n := by
  obtain ⟨g, hg⟩ := h.exists_coefficients_total
  exact ⟨g, fun r n hr => hg r n (by omega)⟩

end ScalarHull
