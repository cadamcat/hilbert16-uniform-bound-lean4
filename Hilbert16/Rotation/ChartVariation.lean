import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Challenge
import Hilbert16.Rotation.Basic
import Hilbert16.Rotation.MixedVariation
import Hilbert16.Rotation.PolynomialVariation
import Hilbert16.Rotation.ReturnChart
import Hilbert16.Rotation.Section
/-! # Nonzero parameter derivative of the rotation displacement -/

noncomputable section

namespace Hilbert16.Rotation

open Hilbert16.Blueprint Set Filter
open scoped Topology

namespace AnalyticRotationReturn

variable {V : PolynomialVectorField} {z : ℝ → Plane} {T : ℝ}

/-- The parameterized trajectory starting at the base section point. -/
def parameterTrajectory (R : AnalyticRotationReturn V z T) : ℝ × ℝ → Plane :=
  fun p => R.flow ((p.1, z 0), p.2)

/-- The actual parameter variation, obtained by differentiating the joint analytic transfer. -/
def parameterVariation (R : AnalyticRotationReturn V z T) (t : ℝ) : Plane :=
  fderiv ℝ R.parameterTrajectory (0, t) (1, 0)

/-- The jointly analytic transfer restricts to a jointly analytic parameter-time trajectory. -/
theorem analyticAt_parameterTrajectory (R : AnalyticRotationReturn V z T)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (2 * T)) :
    AnalyticAt ℝ R.parameterTrajectory (0, t) := by
  exact AnalyticAt.comp (g := R.flow)
    (f := fun p : ℝ × ℝ => ((p.1, z 0), p.2)) (x := (0, t))
    (R.flow_analytic _ ⟨R.domain_base, ht⟩)
    ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)

/-- Nearby parameters share the fixed initial state of the base parameter trajectory. -/
theorem parameter_initial_eventually (R : AnalyticRotationReturn V z T) :
    ∀ᶠ μ in 𝓝 (0 : ℝ), R.parameterTrajectory (μ, 0) = z 0 := by
  have hmem : ∀ᶠ μ in 𝓝 (0 : ℝ), (μ, z 0) ∈ R.domain :=
    (continuousAt_id.prodMk continuousAt_const).eventually_mem
      (R.domain_open.mem_nhds R.domain_base)
  filter_upwards [hmem] with μ hμ
  exact R.flow_initial μ (z 0) hμ

/-- Differentiating the fixed initial-state contract gives zero initial parameter variation. -/
theorem parameterVariation_zero (R : AnalyticRotationReturn V z T) (hT : 0 < T) :
    R.parameterVariation 0 = 0 := by
  have ha := R.analyticAt_parameterTrajectory (t := 0) ⟨le_rfl, by positivity⟩
  have h : HasDerivAt (fun μ : ℝ => R.parameterTrajectory (μ, 0)) (R.parameterVariation 0) 0 :=
    ha.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun μ : ℝ => (μ, (0 : ℝ))) (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
  exact h.unique ((hasDerivAt_const 0 (z 0)).congr_of_eventuallyEq R.parameter_initial_eventually)

/-- The actual parameter variation satisfies the inhomogeneous rotation variational ODE. -/
theorem parameterVariation_ode (R : AnalyticRotationReturn V z T)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (2 * T)) :
    HasDerivAt R.parameterVariation
      (fderiv ℝ V.toFun (z t) (R.parameterVariation t) + quarterTurn (V.toFun (z t))) t := by
  have hmem : ∀ᶠ μ in 𝓝 (0 : ℝ), (μ, z 0) ∈ R.domain :=
    (continuousAt_id.prodMk continuousAt_const).eventually_mem
      (R.domain_open.mem_nhds R.domain_base)
  have hode : ∀ᶠ μ in 𝓝 (0 : ℝ),
      HasDerivAt (fun s => R.parameterTrajectory (μ, s))
        ((rotate V μ).toFun (R.parameterTrajectory (μ, t))) t := by
    filter_upwards [hmem] with μ hμ
    exact R.flow_ode μ (z 0) hμ t ht
  have h := hasDerivAt_rotation_parameter_variation (R.analyticAt_parameterTrajectory ht) hode
  change HasDerivAt (fun s => fderiv ℝ R.parameterTrajectory (0, s) (1, 0)) _ t
  simpa only [parameterVariation, parameterTrajectory, R.flow_base t ht] using h

/-- Evaluating the parameter trajectory at a varying return time adds the tangent correction. -/
theorem parameter_return_correction (R : AnalyticRotationReturn V z T) (hT : 0 < T) :
    deriv (fun μ => R.returnCoordinate (0, μ)) 0 • R.transversal.direction =
      R.parameterVariation T + deriv (fun μ => R.returnTime (0, μ)) 0 • V.toFun (z T) := by
  have hTmem : T ∈ Icc (0 : ℝ) (2 * T) := ⟨hT.le, by linarith⟩
  have hH := R.analyticAt_parameterTrajectory hTmem
  have hτ : HasDerivAt (fun μ => R.returnTime (0, μ))
      (deriv (fun μ => R.returnTime (0, μ)) 0) 0 :=
    (R.returnTime_analytic.comp (analyticAt_const.prod analyticAt_id)).differentiableAt.hasDerivAt
  have hP : HasDerivAt (fun μ => R.returnCoordinate (0, μ))
      (deriv (fun μ => R.returnCoordinate (0, μ)) 0) 0 :=
    (R.returnCoordinate_analytic.comp (analyticAt_const.prod analyticAt_id)).differentiableAt.hasDerivAt
  have hpath : HasDerivAt (fun μ => R.parameterTrajectory (μ, R.returnTime (0, μ)))
      (fderiv ℝ R.parameterTrajectory (0, T)
        (1, deriv (fun μ => R.returnTime (0, μ)) 0)) 0 := by
    have hH' : HasFDerivAt R.parameterTrajectory (fderiv ℝ R.parameterTrajectory (0, T))
        (0, R.returnTime (0, 0)) := by
      simpa only [R.returnTime_base] using hH.differentiableAt.hasFDerivAt
    exact hH'.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prodMk hτ)
  have htime : fderiv ℝ R.parameterTrajectory (0, T) (0, 1) = V.toFun (z T) := by
    have h := hH.differentiableAt.hasFDerivAt.comp_hasDerivAt T
      ((hasDerivAt_const T (0 : ℝ)).prodMk (hasDerivAt_id T))
    have ho := R.flow_ode 0 (z 0) R.domain_base T hTmem
    have heq := h.unique ho
    simpa [parameterTrajectory, rotate_toFun, R.flow_base T hTmem] using heq
  have hcoeff (c : ℝ) : fderiv ℝ R.parameterTrajectory (0, T) (1, c) =
      R.parameterVariation T + c • V.toFun (z T) := by
    have hp : ((1, c) : ℝ × ℝ) = (1, 0) + c • (0, 1) := by ext <;> simp
    rw [hp, map_add, map_smul, htime]
    rfl
  have hpath' : HasDerivAt (fun μ => R.parameterTrajectory (μ, R.returnTime (0, μ)))
      (R.parameterVariation T + deriv (fun μ => R.returnTime (0, μ)) 0 • V.toFun (z T)) 0 := by
    rwa [hcoeff] at hpath
  have hsection := (R.transversal.hasDerivAt_section (z 0) (R.returnCoordinate (0, 0))).scomp (h := fun μ : ℝ => R.returnCoordinate (0, μ)) (0 : ℝ) hP
  have hreturn : (fun μ => R.parameterTrajectory (μ, R.returnTime (0, μ))) =ᶠ[𝓝 (0 : ℝ)]
      (fun μ => R.transversal.parametrize (z 0) (R.returnCoordinate (0, μ))) := by
    have h := (continuousAt_const.prodMk continuousAt_id).eventually R.return_state
    filter_upwards [h] with μ hμ
    simpa [parameterTrajectory] using hμ
  exact hsection.unique (hpath'.congr_of_eventuallyEq hreturn.symm)

/-- The analytic return displacement has a nonzero derivative in the rotation parameter. -/
theorem returnCoordinate_parameter_ne_zero (R : AnalyticRotationReturn V z T)
    (hz : IsSolution V z) (hT : 0 < T) (hnonconstant : ∃ s t : ℝ, z s ≠ z t) :
    deriv (fun μ => R.returnCoordinate (0, μ)) 0 ≠ 0 := by
  apply polynomial_return_variation_ne_zero hz hnonconstant hT (R.parameterVariation_zero hT)
    (u := R.parameterVariation)
  · intro t ht
    exact R.parameterVariation_ode ⟨ht.1, by linarith [ht.2]⟩
  · exact R.parameter_return_correction hT

end AnalyticRotationReturn

end Hilbert16.Rotation
