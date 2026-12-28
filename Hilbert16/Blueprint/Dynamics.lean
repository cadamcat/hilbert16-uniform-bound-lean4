import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
/-!
# The dynamical interfaces for the final count

Hyperbolicity is expressed by the transverse variational multiplier. The final
reduction concerns arbitrary finite selections, so it assumes no prior
finiteness of the set of limit cycles.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- The fixed spatial square used for geometric subdivision. -/
def square : Set Plane := {z | |z.1| < 1 ∧ |z.2| < 1}

/-- The divergence, computed from the two coordinate polynomials. -/
def divergence (V : PolynomialVectorField) (z : Plane) : ℝ :=
  let coordinates : Fin 2 → ℝ := fun i => if i = 0 then z.1 else z.2
  MvPolynomial.eval coordinates (MvPolynomial.pderiv 0 V.P) +
    MvPolynomial.eval coordinates (MvPolynomial.pderiv 1 V.Q)

/-- A hyperbolic periodic orbit has transverse variational multiplier different
from one. This is independent of the periodic witness and its multiplicity. -/
def IsHyperbolicOrbit (V : PolynomialVectorField) (C : Set Plane) : Prop :=
  ∃ (z : ℝ → Plane) (T : ℝ), IsSolution V z ∧ 0 < T ∧
    Function.Periodic z T ∧ (∃ s t : ℝ, z s ≠ z t) ∧ C = range z ∧
      Real.exp (∫ t in (0 : ℝ)..T, divergence V (z t)) ≠ 1

def hyperbolicCyclesInSquare (V : PolynomialVectorField) : Set (Set Plane) :=
  {C | IsHyperbolicOrbit V C ∧ C ⊆ square}

/-- A constant rotation preserves polynomial degree. -/
def rotate (V : PolynomialVectorField) (μ : ℝ) : PolynomialVectorField :=
  ⟨V.P - MvPolynomial.C μ * V.Q, V.Q + MvPolynomial.C μ * V.P⟩

/-- Pullback by the affine spatial change `z = a + R u`. -/
def rescale (V : PolynomialVectorField) (a : Plane) (R : ℝ) : PolynomialVectorField :=
  let substitution : Fin 2 → MvPolynomial (Fin 2) ℝ := fun i =>
    MvPolynomial.C (if i = 0 then a.1 else a.2) +
      MvPolynomial.C R * MvPolynomial.X i
  ⟨MvPolynomial.C R⁻¹ * MvPolynomial.eval₂ MvPolynomial.C substitution V.P,
    MvPolynomial.C R⁻¹ * MvPolynomial.eval₂ MvPolynomial.C substitution V.Q⟩

def inverseScale (a : Plane) (R : ℝ) (z : Plane) : Plane :=
  ((z.1 - a.1) / R, (z.2 - a.2) / R)

/-- Every fixed finite selection can be put strictly inside the square,
preserving degree, isolation, and distinctness. -/
def FiniteSelectionScaling : Prop :=
  ∀ (d : ℕ) (V : PolynomialVectorField) (S : Finset (Set Plane)),
    V.DegreeLE d → (∀ C ∈ S, IsLimitCycle V C) →
      ∃ (a : Plane) (R : ℝ), 0 < R ∧ (rescale V a R).DegreeLE d ∧
        Function.Injective (fun C : Set Plane => inverseScale a R '' C) ∧
        ∀ C ∈ S, IsLimitCycle (rescale V a R) (inverseScale a R '' C) ∧
          inverseScale a R '' C ⊆ square

/-- One common small nonzero rotation realizes at least the selected total
count by hyperbolic orbits. It need not preserve one orbit per neighborhood. -/
def FiniteSelectionRotation : Prop :=
  ∀ (d : ℕ) (V : PolynomialVectorField) (S : Finset (Set Plane)) (ε : ℝ),
    V.DegreeLE d → (∀ C ∈ S, IsLimitCycle V C ∧ C ⊆ square) → 0 < ε →
      ∃ (μ : ℝ) (T : Finset (Set Plane)), 0 < |μ| ∧ |μ| < ε ∧
        (rotate V μ).DegreeLE d ∧ S.card ≤ T.card ∧
          ∀ C ∈ T, C ∈ hyperbolicCyclesInSquare (rotate V μ)

/-- A finite atlas of fixed regular open matching systems. Parameter maps have
only the field as an input; endpoints are unknowns in each system. -/
structure MatchingAtlas (d : ℕ) where
  count : ℕ
  parameterDimension : Fin count → ℕ
  unknownDimension : Fin count → ℕ
  equationCount : Fin count → ℕ
  system : ∀ i, OpenSystem (parameterDimension i) (unknownDimension i) (equationCount i)
  regular : ∀ i, (system i).RowRegular
  parameter : ∀ i, PolynomialVectorField → Space (parameterDimension i)
  representation : ∀ i, PolynomialVectorField → Set Plane → Space (unknownDimension i) → Prop
  representation_zero : ∀ i V C x, representation i V C x →
    x ∈ (system i).fiber (parameter i V)
  exceptionalBound : ℕ
  exceptional : PolynomialVectorField → Set (Set Plane)
  exceptional_bound : ∀ V, V.DegreeLE d → (exceptional V).encard ≤ exceptionalBound
  complete : ∀ V C, V.DegreeLE d → IsHyperbolicOrbit V C → C ⊆ square →
    C ∉ exceptional V → ∃ i x, representation i V C x
  component_injection : ∀ i V C D x y, V.DegreeLE d →
    IsHyperbolicOrbit V C → IsHyperbolicOrbit V D →
    representation i V C x → representation i V D y →
    connectedComponentIn ((system i).fiber (parameter i V)) x =
      connectedComponentIn ((system i).fiber (parameter i V)) y → C = D

/-- Every regular minor chart must retain the full absolute-zero closure. -/
def MatchingAtlas.AbsoluteZero {d : ℕ} (A : MatchingAtlas d) : Prop :=
  ∀ i, (A.system i).AbsoluteZeroClosure

/-- The conclusion used before the arbitrary finite-selection argument. -/
def HyperbolicSquareBound (d : ℕ) : Prop :=
  ∃ B : ℕ, ∀ V : PolynomialVectorField, V.DegreeLE d →
    (hyperbolicCyclesInSquare V).encard ≤ B

end Hilbert16.Blueprint
