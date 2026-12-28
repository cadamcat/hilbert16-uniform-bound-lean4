import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Foundations.PeriodicCurve
import Hilbert16.Challenge
import Hilbert16.Rotation.OrbitWitness
import Hilbert16.Rotation.ReturnChart
/-!
# Local rotation charts inside prescribed neighborhoods

The periodic-curve and compact-trajectory dependence theorems give a concrete analytic return
chart. Its small return roots are global periodic orbits in the requested neighborhood, and
the parameter derivative of displacement is nonzero.
-/

noncomputable section

namespace Hilbert16.Rotation

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- Every periodic orbit has a local analytic rotation chart in any open neighborhood of its
image. The selected base trajectory is injective over one half-open period. -/
theorem exists_local_rotation_chart {V : PolynomialVectorField} {C U : Set Plane}
    (hC : IsPeriodicOrbit V C) (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ (z : ℝ → Plane) (T : ℝ) (R : AnalyticRotationReturn V z T) (ρ : ℝ),
      IsSolution V z ∧ 0 < T ∧ Function.Periodic z T ∧ C = range z ∧
      Set.InjOn z (Ico 0 T) ∧ 0 < ρ ∧
      AnalyticAt ℝ R.displacement (0, 0) ∧ R.displacement (0, 0) = 0 ∧
      deriv (fun μ => R.displacement (0, μ)) 0 ≠ 0 ∧
      ∀ μ r : ℝ, |μ| < ρ → |r| < ρ →
        R.orbit (r, μ) ⊆ U ∧
        (R.displacement (r, μ) = 0 → IsPeriodicOrbit (rotate V μ) (R.orbit (r, μ))) := by
  obtain ⟨z, T, hz, hT, hperiodic, hrange, hinjective, hfield⟩ := Packages.periodic_curve V C hC
  have hnonconstant := solution_nonconstant_of_field_ne_zero hz (hfield 0)
  obtain ⟨R⟩ := exists_analytic_rotation_return hz hT hperiodic hnonconstant
  have hbaseU : ∀ t : ℝ, z t ∈ U := by
    intro t
    apply hCU
    rw [hrange]
    exact mem_range_self t
  have hgood : ∀ᶠ q in 𝓝 (0, 0), R.orbit q ⊆ U ∧
      (R.displacement q = 0 → IsPeriodicOrbit (rotate V q.2) (R.orbit q)) :=
    (R.orbit_eventually_subset hU hbaseU).and R.periodic_orbit_eventually
  obtain ⟨ρ, hρ, hρgood⟩ := Metric.eventually_nhds_iff.mp hgood
  refine ⟨z, T, R, ρ, hz, hT, hperiodic, hrange, hinjective, hρ,
    R.displacement_analytic, R.displacement_base,
    R.displacement_parameter_ne_zero hz hT hnonconstant, ?_⟩
  intro μ r hμ hr
  apply hρgood
  simpa [Prod.dist_eq, Real.dist_eq] using max_lt hr hμ

end Hilbert16.Rotation
