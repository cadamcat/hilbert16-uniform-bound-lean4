import Mathlib.MeasureTheory.Function.Jacobian
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Flows.PeriodicCurve
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum

/-!
# `periodic_curve`

One declaration of `Hilbert16.Blueprint.Foundations`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint.Packages

open Set MeasureTheory MeasureTheory.Measure

/-- A periodic polynomial trajectory has a positive period on which its
parameterization is injective, and it contains no equilibrium point.
Source: 09-subdivision.tex:688–744; 11-counting.tex:938–960. -/
theorem periodic_curve (V : PolynomialVectorField) (C : Set Plane)
    (hC : IsPeriodicOrbit V C) :
    ∃ (z : ℝ → Plane) (T : ℝ), IsSolution V z ∧ 0 < T ∧
      Function.Periodic z T ∧ C = range z ∧ Set.InjOn z (Ico 0 T) ∧
        ∀ t : ℝ, V.toFun (z t) ≠ 0 := by apply @_root_.Hilbert16.Blueprint.Packages.periodic_curve_proof <;> assumption
