import Mathlib.MeasureTheory.Function.Jacobian
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Flows.Basic
import Hilbert16.Flows.PeriodicOrbit
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
noncomputable section

namespace Hilbert16.Blueprint.Packages

/-- A periodic orbit admits a least-period parameterization without equilibria. -/
theorem periodic_curve_proof (V : PolynomialVectorField) (C : Set Plane)
    (hC : IsPeriodicOrbit V C) :
    ∃ (z : ℝ → Plane) (T : ℝ), IsSolution V z ∧ 0 < T ∧
      Function.Periodic z T ∧ C = Set.range z ∧ Set.InjOn z (Set.Ico 0 T) ∧
        ∀ t : ℝ, V.toFun (z t) ≠ 0 := by
  obtain ⟨z, T, hz, hT, hperiodic, hnonconstant, hCeq⟩ := hC
  obtain ⟨τ, hτ, hτperiodic, hτinjective, hτnonzero⟩ :=
    Hilbert16.Flows.IsSolution.exists_minimal_period hz hT hperiodic hnonconstant
  exact ⟨z, τ, hz, hτ, hτperiodic, hCeq, hτinjective, hτnonzero⟩

end Hilbert16.Blueprint.Packages
