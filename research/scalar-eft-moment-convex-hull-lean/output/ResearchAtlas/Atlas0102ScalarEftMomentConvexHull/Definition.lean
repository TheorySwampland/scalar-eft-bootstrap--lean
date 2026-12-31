module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Scalarless twice-subtracted dispersion data in four dimensions

Equations (F1)–(F7) of the
[Atlas formulation record](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/records/scalar-eft-convex-hull-refinement-2026-10-22.md)
specify formal coefficients and positive measures.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace ResearchAtlas.Atlas0102ScalarEftMomentConvexHull

/-- The indices of crossing invariants of degree at least two in (F1). -/
abbrev Index : Type := {i : ℕ × ℕ // 2 * i.1 + 3 * i.2 ≥ 2}

/-- Each independent crossing invariant has one real coordinate, with the product topology. -/
abbrev Coefficients : Type := Index → ℝ

/-- Coefficient of `s^(k-q) u^q` in (F1). Each summand is homogeneous of degree `k`,
so the coefficient is the coefficient of `z^q` after setting `s = 1` and `u = z`. -/
def crossingCoefficient (g : Coefficients) (k q : ℕ) : ℝ :=
  let z : Polynomial ℝ := Polynomial.X
  ∑ m ∈ Finset.range (k + 1), ∑ n ∈ Finset.range (k + 1),
    if h : 2 * m + 3 * n = k ∧ 2 ≤ k then
      g ⟨(m, n), h.2.trans_eq h.1.symm⟩ *
        (((1 + z^2 + (1 + z)^2)^m * (-(z * (1 + z)))^n).coeff q)
    else 0

/-- Coefficient of `z^n` in the Legendre polynomial `P_j(1+2z)`, including its zero tail (F2). -/
def legendreCoefficient (j n : ℕ) : ℝ :=
  if n ≤ j then (Nat.factorial (j + n) : ℝ) /
    ((Nat.factorial (j - n) : ℝ) * (Nat.factorial n : ℝ)^2)
  else 0

/-- Four-dimensional twice-subtracted angular kernel `w_{j;kq}` (F2). -/
def angularKernel (j k q : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (q + 1),
    ((k - n).choose (q - n) : ℝ) *
      ((if n = q then 1 else 0) + (-1 : ℝ)^(k - n)) * legendreCoefficient j n

/-- A point `(i,y)` has even spin `j = 2(i+1)` and mass squared `y ≥ 1` in gap units.
A positive measure on this countable disjoint union records all the measures `p_j` in (F3). -/
abbrev SpectralPoint : Type := ℕ × Set.Ici (1 : ℝ)

/-- The signed integrand in (F3), with the mass-squared factor `y^(2-k)`. -/
def moment (k q : ℕ) (x : SpectralPoint) : ℝ :=
  (x.2 : ℝ) ^ (2 - (k : ℤ)) * angularKernel (2 * (x.1 + 1)) k q

/-- Raw feasibility in (F1)–(F3). A single positive Borel probability measure satisfies
every moment equation. Integrability on the full spectrum imposes the absolute spin sum. -/
def Feasible (g : Coefficients) (p : Measure SpectralPoint) : Prop :=
  g ⟨(1, 0), le_refl 2⟩ = 1 ∧ p Set.univ = 1 ∧
  ∀ k q : ℕ, 2 ≤ k → q ≤ k - 2 →
    Integrable (moment k q) p ∧ crossingCoefficient g k q = ∫ x, moment k q x ∂p

/-- The coefficientwise closure of the projection of raw feasible pairs (F4). -/
def coefficientBody : Set Coefficients :=
  closure {g | ∃ p, Feasible g p}

/-- The threshold weight `b = |λ₂|²/g₂` lies in the closed unit interval (F5). -/
abbrev Weight : Type := Set.Icc (0 : ℝ) 1

/-- The unit mass-squared spin-two point of (F5). -/
def thresholdPoint : SpectralPoint := (0, ⟨1, le_rfl⟩)

/-- The raw marked set `G_μ` (F5)–(F6). A positive remainder gives zero mass to the
open region below the second threshold. All remaining mass may lie strictly above it. -/
def thresholdSet (μ : ℝ) : Set (Coefficients × Weight) :=
  {z | ∃ r : Measure SpectralPoint,
    r {x | (x.2 : ℝ) < μ} = 0 ∧
    Feasible z.1 (ENNReal.ofReal (z.2 : ℝ) • Measure.dirac thresholdPoint + r)}

/-- Supremum of the marked weights in raw `G_μ` (F6). -/
def optimalWeight (μ : ℝ) : ℝ :=
  sSup ((fun z : Coefficients × Weight => (z.2 : ℝ)) '' thresholdSet μ)

/-- `E_μ`, the optimal-weight slice after closure in `V × [0,1]` (F6). -/
def limitingMaximizers (μ : ℝ) : Set Coefficients :=
  {g | ∃ b : Weight, (b : ℝ) = optimalWeight μ ∧ (g, b) ∈ closure (thresholdSet μ)}

/-- Mass-squared scaling with the amplitude renormalized to `g₂ = 1` (F7). -/
def scaleMass (factor : ℝ) (g : Coefficients) : Coefficients :=
  fun i => factor ^ (2 - ((2 * i.1.1 + 3 * i.1.2 : ℕ) : ℤ)) * g i

/-- The remaining proposition (CH-M-rem) in the admitted Atlas entry. The generators
run over all thresholds, finite mass scalings and limiting maximizers. -/
def MomentHullConjecture : Prop :=
    (∀ μ : ℝ, 1 < μ → 0 < optimalWeight μ) ∧
    coefficientBody = closure (convexHull ℝ
      {g | ∃ μ : ℝ, 1 < μ ∧ ∃ factor : ℝ, 1 ≤ factor ∧
        ∃ e ∈ limitingMaximizers μ, g = scaleMass factor e})

end ResearchAtlas.Atlas0102ScalarEftMomentConvexHull
