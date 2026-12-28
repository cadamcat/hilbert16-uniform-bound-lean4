import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Challenge
import Hilbert16.Rotation.OrbitWitness
import Hilbert16.Rotation.ReturnChart
import Hilbert16.Rotation.Section
import Hilbert16.Rotation.SectionDeterminant
import Hilbert16.Rotation.StateVariation
/-! # Spatial variations of the analytic rotation return chart -/

noncomputable section

namespace Hilbert16.Rotation

open Hilbert16.Blueprint Set Filter
open scoped Topology

namespace AnalyticRotationReturn

variable {V : PolynomialVectorField} {z : ℝ → Plane} {T : ℝ}

/-- The flow from a variable section point at a fixed rotation parameter. -/
def sectionTrajectory (R : AnalyticRotationReturn V z T) (μ : ℝ) : ℝ × ℝ → Plane :=
  fun p => R.flow ((μ, R.transversal.parametrize (z 0) p.1), p.2)

/-- Spatial variation along a member of the return family. -/
def stateVariation (R : AnalyticRotationReturn V z T) (q : ℝ × ℝ) (t : ℝ) : Plane :=
  fderiv ℝ (R.sectionTrajectory q.2) (q.1, t) (1, 0)

/-- The section-time restriction of the analytic transfer remains jointly analytic. -/
theorem analyticAt_sectionTrajectory (R : AnalyticRotationReturn V z T)
    {q : ℝ × ℝ} {t : ℝ}
    (hq : (q.2, R.transversal.parametrize (z 0) q.1) ∈ R.domain)
    (ht : t ∈ Icc (0 : ℝ) (2 * T)) :
    AnalyticAt ℝ (R.sectionTrajectory q.2) (q.1, t) := by
  have hsec : AnalyticAt ℝ
      (fun p : ℝ × ℝ => R.transversal.parametrize (z 0) p.1) (q.1, t) :=
    AnalyticAt.comp (g := R.transversal.parametrize (z 0)) (f := fun p : ℝ × ℝ => p.1)
      (x := (q.1, t)) (R.transversal.analyticAt_section (z 0) q.1) analyticAt_fst
  exact AnalyticAt.comp (g := R.flow)
    (f := fun p : ℝ × ℝ => ((q.2, R.transversal.parametrize (z 0) p.1), p.2))
    (x := (q.1, t)) (R.flow_analytic _ ⟨hq, ht⟩)
    ((analyticAt_const.prod hsec).prod analyticAt_snd)

/-- The domain contract persists under small changes of the section coordinate. -/
theorem section_initial_mem (R : AnalyticRotationReturn V z T) {q : ℝ × ℝ}
    (hq : (q.2, R.transversal.parametrize (z 0) q.1) ∈ R.domain) :
    ∀ᶠ r in 𝓝 q.1, (q.2, R.transversal.parametrize (z 0) r) ∈ R.domain :=
  (continuousAt_const.prodMk (R.transversal.analyticAt_section (z 0) q.1).continuousAt).eventually_mem
    (R.domain_open.mem_nhds hq)

/-- The initial spatial variation is exactly the section direction. -/
theorem stateVariation_initial (R : AnalyticRotationReturn V z T) {q : ℝ × ℝ}
    (hT : 0 ≤ T) (hq : (q.2, R.transversal.parametrize (z 0) q.1) ∈ R.domain) :
    R.stateVariation q 0 = R.transversal.direction := by
  have hH := R.analyticAt_sectionTrajectory hq (t := 0) ⟨le_rfl, by positivity⟩
  have hd : HasDerivAt (fun r => R.sectionTrajectory q.2 (r, 0)) (R.stateVariation q 0) q.1 :=
    hH.differentiableAt.hasFDerivAt.comp_hasDerivAt
      (f := fun r : ℝ => (r, (0 : ℝ))) q.1
      ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 (0 : ℝ)))
  have heq : (fun r => R.sectionTrajectory q.2 (r, 0)) =ᶠ[𝓝 q.1]
      R.transversal.parametrize (z 0) := by
    filter_upwards [R.section_initial_mem hq] with r hr
    exact R.flow_initial _ _ hr
  exact hd.unique ((R.transversal.hasDerivAt_section (z 0) q.1).congr_of_eventuallyEq heq)

/-- The actual section variation solves the homogeneous variational equation. -/
theorem stateVariation_ode (R : AnalyticRotationReturn V z T) {q : ℝ × ℝ} {t : ℝ}
    (hq : (q.2, R.transversal.parametrize (z 0) q.1) ∈ R.domain)
    (ht : t ∈ Icc (0 : ℝ) (2 * T)) :
    HasDerivAt (R.stateVariation q)
      (fderiv ℝ (rotate V q.2).toFun (R.sectionTrajectory q.2 (q.1, t))
        (R.stateVariation q t)) t := by
  have ho : ∀ᶠ r in 𝓝 q.1, HasDerivAt (fun u => R.sectionTrajectory q.2 (r, u))
      ((rotate V q.2).toFun (R.sectionTrajectory q.2 (r, t))) t := by
    filter_upwards [R.section_initial_mem hq] with r hr
    exact R.flow_ode _ _ hr t ht
  exact hasDerivAt_state_variation (R.analyticAt_sectionTrajectory hq ht) ho

/-- Differentiating the returned state in the section coordinate adds the tangent correction
from the varying return time. -/
theorem state_return_correction (R : AnalyticRotationReturn V z T) {q : ℝ × ℝ}
    (hq : (q.2, R.transversal.parametrize (z 0) q.1) ∈ R.domain)
    (hwindow : R.returnTime q ∈ Icc (0 : ℝ) (2 * T))
    (hτ : AnalyticAt ℝ R.returnTime q) (hP : AnalyticAt ℝ R.returnCoordinate q)
    (hreturn : ∀ᶠ p in 𝓝 q,
      R.flow ((p.2, R.transversal.parametrize (z 0) p.1), R.returnTime p) =
        R.transversal.parametrize (z 0) (R.returnCoordinate p)) :
    deriv (fun r => R.returnCoordinate (r, q.2)) q.1 • R.transversal.direction =
      R.stateVariation q (R.returnTime q) +
        deriv (fun r => R.returnTime (r, q.2)) q.1 •
          (rotate V q.2).toFun (R.sectionTrajectory q.2 (q.1, R.returnTime q)) := by
  have hH := R.analyticAt_sectionTrajectory hq hwindow
  have hτline : HasDerivAt (fun r => R.returnTime (r, q.2))
      (deriv (fun r => R.returnTime (r, q.2)) q.1) q.1 :=
    (hτ.comp (analyticAt_id.prod analyticAt_const)).differentiableAt.hasDerivAt
  have hPline : HasDerivAt (fun r => R.returnCoordinate (r, q.2))
      (deriv (fun r => R.returnCoordinate (r, q.2)) q.1) q.1 :=
    (hP.comp (analyticAt_id.prod analyticAt_const)).differentiableAt.hasDerivAt
  have hpath := hH.differentiableAt.hasFDerivAt.comp_hasDerivAt
    (f := fun r : ℝ => (r, R.returnTime (r, q.2))) q.1
    ((hasDerivAt_id q.1).prodMk hτline)
  have htime : fderiv ℝ (R.sectionTrajectory q.2) (q.1, R.returnTime q) (0, 1) =
      (rotate V q.2).toFun (R.sectionTrajectory q.2 (q.1, R.returnTime q)) := by
    have hd := hH.differentiableAt.hasFDerivAt.comp_hasDerivAt
      (f := fun t : ℝ => (q.1, t)) (R.returnTime q)
      ((hasDerivAt_const (R.returnTime q) q.1).prodMk (hasDerivAt_id (R.returnTime q)))
    exact hd.unique (R.flow_ode _ _ hq _ hwindow)
  have hcoeff (c : ℝ) : fderiv ℝ (R.sectionTrajectory q.2) (q.1, R.returnTime q) (1, c) =
      R.stateVariation q (R.returnTime q) + c •
        (rotate V q.2).toFun (R.sectionTrajectory q.2 (q.1, R.returnTime q)) := by
    have hp : ((1, c) : ℝ × ℝ) = (1, 0) + c • (0, 1) := by ext <;> simp
    rw [hp, map_add, map_smul, htime]
    rfl
  have hpath' : HasDerivAt (fun r => R.sectionTrajectory q.2 (r, R.returnTime (r, q.2)))
      (R.stateVariation q (R.returnTime q) + deriv (fun r => R.returnTime (r, q.2)) q.1 •
        (rotate V q.2).toFun (R.sectionTrajectory q.2 (q.1, R.returnTime q))) q.1 := by
    simpa only [Function.comp_def, hcoeff] using hpath
  have hsection := (R.transversal.hasDerivAt_section (z 0) (R.returnCoordinate q)).scomp
    (h := fun r : ℝ => R.returnCoordinate (r, q.2)) q.1 hPline
  have heq : (fun r => R.sectionTrajectory q.2 (r, R.returnTime (r, q.2))) =ᶠ[𝓝 q.1]
      (fun r => R.transversal.parametrize (z 0) (R.returnCoordinate (r, q.2))) := by
    have h := (continuousAt_id.prodMk continuousAt_const).eventually hreturn
    filter_upwards [h] with r hr
    exact hr
  exact hsection.unique (hpath'.congr_of_eventuallyEq heq.symm)

end AnalyticRotationReturn

end Hilbert16.Rotation
