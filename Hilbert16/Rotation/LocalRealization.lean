import Hilbert16.Blueprint.Dynamics
import Hilbert16.Challenge
import Hilbert16.Rotation.HyperbolicRoots
import Hilbert16.Rotation.LocalChart
import Hilbert16.Rotation.LocalOrbits
import Hilbert16.Rotation.OrbitInjection
import Hilbert16.Rotation.OrbitWitness
import Hilbert16.Rotation.Reduction
import Hilbert16.Rotation.ReturnChart
import Hilbert16.Rotation.ReturnData
/-!
# Realization of local analytic rotation data

The concrete return chart, transverse multiplier, and unique section intersection supply all
local data required for finite selection by constant rotation.
-/

noncomputable section

namespace Hilbert16.Rotation

open Hilbert16.Blueprint Set

/-- An isolated periodic orbit has concrete analytic rotation return data in every prescribed
open isolating neighborhood contained in the square. -/
theorem local_return_realization : LocalReturnRealization := by
  intro V C U hC hU hCU hUsquare hisolation
  obtain ⟨z, T, R, ρ₀, hz, hT, hperiodic, _, hinj, hρ₀, hD, hD0, hμ, hroots⟩ :=
    exists_local_rotation_chart hC.1 hU hCU
  obtain ⟨ρ₁, hρ₁, hinjective⟩ := R.exists_orbit_injection_radius hz hT hperiodic hinj
  obtain ⟨ρ₂, hρ₂, hhyperbolic⟩ := Metric.eventually_nhds_iff.mp (R.hyperbolic_orbit_eventually hT)
  let ρ : ℝ := min ρ₀ (min ρ₁ ρ₂)
  have hρ : 0 < ρ := lt_min hρ₀ (lt_min hρ₁ hρ₂)
  have hsmall₀ {x : ℝ} (hx : |x| < ρ) : |x| < ρ₀ := hx.trans_le (min_le_left _ _)
  have hsmall₁ {x : ℝ} (hx : |x| < ρ) : |x| < ρ₁ :=
    hx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hsmall₂ {x : ℝ} (hx : |x| < ρ) : |x| < ρ₂ :=
    hx.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hrotate0 : rotate V 0 = V := by cases V; simp [rotate]
  apply exists_rotation_return_data_of_isolation (C := C) (D := R.displacement) hρ hD hD0 hμ
    (fun μ r => R.orbit (r, μ)) hisolation
  · intro r hr hroot
    have h := hroots 0 r (by simpa using hρ₀) (hsmall₀ hr)
    exact ⟨by simpa only [hrotate0] using h.2 hroot, h.1⟩
  · intro μ r hμsmall hr hroot hslope
    have horbitU := (hroots μ r (hsmall₀ hμsmall) (hsmall₀ hr)).1
    have hdist : dist (r, μ) (0, 0) < ρ₂ := by
      simpa [Prod.dist_eq, Real.dist_eq] using max_lt (hsmall₂ hr) (hsmall₂ hμsmall)
    have hhyp : IsHyperbolicOrbit (rotate V μ) (R.orbit (r, μ)) :=
      hhyperbolic (y := (r, μ)) hdist hroot hslope
    change (IsHyperbolicOrbit (rotate V μ) (R.orbit (r, μ)) ∧ R.orbit (r, μ) ⊆ square) ∧
      R.orbit (r, μ) ⊆ U
    exact ⟨⟨hhyp, horbitU.trans hUsquare⟩, horbitU⟩
  · intro μ r s hμsmall hr hs _ _ heq
    exact hinjective μ r s (hsmall₁ hμsmall) (hsmall₁ hr) (hsmall₁ hs) heq

end Hilbert16.Rotation
