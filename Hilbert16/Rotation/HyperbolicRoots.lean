import Hilbert16.Blueprint.Dynamics
import Hilbert16.Challenge
import Hilbert16.Flows.Basic
import Hilbert16.Flows.PeriodicExtension
import Hilbert16.Rotation.Basic
import Hilbert16.Rotation.ChartStateVariation
import Hilbert16.Rotation.Multiplier
import Hilbert16.Rotation.OrbitWitness
import Hilbert16.Rotation.ReturnChart
import Hilbert16.Rotation.Section
import Hilbert16.Rotation.SectionDeterminant
/-!
# Hyperbolic periodic orbits from simple return zeros

The spatial return derivative equals the exponential divergence multiplier. Thus a simple
zero of the analytic displacement gives a hyperbolic periodic orbit of the rotated field.
-/

noncomputable section

namespace Hilbert16.Rotation

open Hilbert16.Blueprint Set Filter
open scoped Topology

namespace AnalyticRotationReturn

variable {V : PolynomialVectorField} {z : ℝ → Plane} {T : ℝ}

/-- The section remains transverse to the rotated field at all nearby initial points. -/
theorem initial_determinant_eventually_ne_zero (R : AnalyticRotationReturn V z T) :
    ∀ᶠ q in 𝓝 (0, 0),
      determinant ((rotate V q.2).toFun (R.transversal.parametrize (z 0) q.1))
        R.transversal.direction ≠ 0 := by
  have hsec : Continuous (R.transversal.parametrize (z 0)) := by
    change Continuous (fun r : ℝ => z 0 + r • R.transversal.direction)
    fun_prop
  have hfield : Continuous (fun q : ℝ × ℝ => V.toFun (R.transversal.parametrize (z 0) q.1)) :=
    (Hilbert16.Flows.PolynomialVectorField.contDiff V).continuous.comp (hsec.comp continuous_fst)
  have hstate : Continuous (fun q : ℝ × ℝ =>
      (rotate V q.2).toFun (R.transversal.parametrize (z 0) q.1)) := by
    simp only [rotate_toFun]
    exact (hfield.fst.sub (continuous_snd.mul hfield.snd)).prodMk
      (hfield.snd.add (continuous_snd.mul hfield.fst))
  have hnormal : Continuous (fun q : ℝ × ℝ =>
      R.transversal.normal ((rotate V q.2).toFun (R.transversal.parametrize (z 0) q.1))) := by
    exact R.transversal.normal.continuous.comp hstate
  have hbase : R.transversal.normal ((rotate V 0).toFun (R.transversal.parametrize (z 0) 0)) ≠ 0 := by
    simpa [rotate_toFun] using R.transversal.transverse
  filter_upwards [hnormal.continuousAt.eventually_ne hbase] with q hq
  exact R.transversal.determinant_direction_ne_zero hq

/-- Every sufficiently near simple displacement zero yields a hyperbolic periodic orbit. -/
theorem hyperbolic_orbit_eventually (R : AnalyticRotationReturn V z T) (hT : 0 < T) :
    ∀ᶠ q in 𝓝 (0, 0), R.displacement q = 0 →
      deriv (fun r => R.displacement (r, q.2)) q.1 ≠ 0 →
        IsHyperbolicOrbit (rotate V q.2) (R.orbit q) := by
  filter_upwards [R.returnTime_window, R.initial_mem, R.return_state.eventually_nhds,
    R.returnTime_analytic.eventually_analyticAt, R.returnCoordinate_analytic.eventually_analyticAt,
    R.initial_determinant_eventually_ne_zero, R.initial_field_eventually_ne_zero]
    with q hwindow hmem hreturn hτ hP hdet hfield
  intro hroot hsimple
  let γ : ℝ → Plane := fun t => R.sectionTrajectory q.2 (q.1, t)
  let Γ : ℝ → Plane := Hilbert16.Flows.periodicExtension γ (R.returnTime q)
  have hsegment : ∀ t ∈ Icc 0 (R.returnTime q),
      HasDerivAt γ ((rotate V q.2).toFun (γ t)) t := by
    intro t ht
    exact R.flow_ode _ _ hmem t ⟨ht.1, ht.2.trans hwindow.2.le⟩
  have hinitial : γ 0 = R.transversal.parametrize (z 0) q.1 := R.flow_initial _ _ hmem
  have hfix : R.returnCoordinate q = q.1 := sub_eq_zero.mp hroot
  have hclosed : γ (R.returnTime q) = γ 0 :=
    hreturn.self_of_nhds.trans ((congrArg (R.transversal.parametrize (z 0)) hfix).trans hinitial.symm)
  have hΓ : IsSolution (rotate V q.2) Γ :=
    Hilbert16.Flows.periodicExtension_isSolution hwindow.1 hsegment hclosed
  have hΓseg : ∀ t ∈ Icc 0 (R.returnTime q), Γ t = γ t :=
    fun t ht => Hilbert16.Flows.periodicExtension_eq_of_mem_Icc γ hwindow.1 hclosed ht
  have hzero : (0 : ℝ) ∈ Icc 0 (R.returnTime q) := ⟨le_rfl, hwindow.1.le⟩
  have hlast : R.returnTime q ∈ Icc 0 (R.returnTime q) := ⟨hwindow.1.le, le_rfl⟩
  have hΓ0 : Γ 0 = R.transversal.parametrize (z 0) q.1 := (hΓseg 0 hzero).trans hinitial
  have hΓclosed : Γ (R.returnTime q) = Γ 0 := by rw [hΓseg _ hlast, hΓseg _ hzero, hclosed]
  have hu : ∀ t ∈ Icc 0 (R.returnTime q),
      HasDerivAt (R.stateVariation q)
        (fderiv ℝ (rotate V q.2).toFun (Γ t) (R.stateVariation q t)) t := by
    intro t ht
    rw [hΓseg t ht]
    exact R.stateVariation_ode hmem ⟨ht.1, ht.2.trans hwindow.2.le⟩
  have hcorrection : deriv (fun r => R.returnCoordinate (r, q.2)) q.1 • R.transversal.direction =
      R.stateVariation q (R.returnTime q) + deriv (fun r => R.returnTime (r, q.2)) q.1 •
        (rotate V q.2).toFun (Γ (R.returnTime q)) := by
    rw [hΓseg _ hlast]
    exact R.state_return_correction hmem ⟨hwindow.1.le, hwindow.2.le⟩ hτ hP hreturn
  have hmultiplier : deriv (fun r => R.returnCoordinate (r, q.2)) q.1 =
      Real.exp (∫ t in (0 : ℝ)..R.returnTime q, divergence (rotate V q.2) (Γ t)) :=
    return_derivative_eq_multiplier hΓ hwindow.1 hΓclosed (R.stateVariation_initial hT.le hmem)
      hu (by rwa [hΓ0]) hcorrection
  have hPline : HasDerivAt (fun r => R.returnCoordinate (r, q.2))
      (deriv (fun r => R.returnCoordinate (r, q.2)) q.1) q.1 :=
    (hP.comp (analyticAt_id.prod analyticAt_const)).differentiableAt.hasDerivAt
  have hD : deriv (fun r => R.displacement (r, q.2)) q.1 =
      deriv (fun r => R.returnCoordinate (r, q.2)) q.1 - 1 := by
    have hf : (fun r => R.displacement (r, q.2)) =
        (fun r => R.returnCoordinate (r, q.2)) - id := by funext r; rfl
    rw [hf]
    exact (hPline.sub (hasDerivAt_id q.1)).deriv
  refine ⟨Γ, R.returnTime q, hΓ, hwindow.1,
    Hilbert16.Flows.periodicExtension_periodic γ hwindow.1,
    solution_nonconstant_of_field_ne_zero hΓ (by rwa [hΓ0]), rfl, ?_⟩
  intro hm
  apply hsimple
  rw [hD, hmultiplier, hm, sub_self]

end AnalyticRotationReturn

end Hilbert16.Rotation
