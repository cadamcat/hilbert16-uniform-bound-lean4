import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Challenge
import Hilbert16.Rotation.Basic
import Hilbert16.Rotation.ChartStateVariation
import Hilbert16.Rotation.ParameterFlow
import Hilbert16.Rotation.ReturnChart
import Hilbert16.Rotation.Section
/-! # Normal coordinates along the rotated return family -/

noncomputable section

namespace Hilbert16.Rotation

open Hilbert16.Blueprint Set Filter
open scoped Topology

namespace AnalyticRotationReturn

variable {V : PolynomialVectorField} {z : ℝ → Plane} {T : ℝ}

/-- The section-coordinate and rotation family of trajectory segments. -/
def trajectoryFamily (R : AnalyticRotationReturn V z T) (p : (ℝ × ℝ) × ℝ) : Plane :=
  R.flow ((p.1.2, R.transversal.parametrize (z 0) p.1.1), p.2)

/-- Orient the section normal by the base velocity, making the base crossing positive. -/
def normalCoordinate (R : AnalyticRotationReturn V z T) (x : Plane) : ℝ :=
  R.transversal.normal (V.toFun (z 0)) * R.transversal.normal (x - z 0)

/-- The time derivative of the oriented normal coordinate along the return family. -/
def normalVelocity (R : AnalyticRotationReturn V z T) (p : (ℝ × ℝ) × ℝ) : ℝ :=
  R.transversal.normal (V.toFun (z 0)) *
    R.transversal.normal ((rotate V p.1.2).toFun (R.trajectoryFamily p))

@[simp] theorem normalCoordinate_section (R : AnalyticRotationReturn V z T) (r : ℝ) :
    R.normalCoordinate (R.transversal.parametrize (z 0) r) = 0 := by
  simp [normalCoordinate]

/-- Joint analyticity of the section-parameter and time family. -/
theorem analyticAt_trajectoryFamily (R : AnalyticRotationReturn V z T) {q : ℝ × ℝ} {t : ℝ}
    (hq : (q.2, R.transversal.parametrize (z 0) q.1) ∈ R.domain)
    (ht : t ∈ Icc (0 : ℝ) (2 * T)) : AnalyticAt ℝ R.trajectoryFamily (q, t) := by
  have hsec : AnalyticAt ℝ
      (fun p : (ℝ × ℝ) × ℝ => R.transversal.parametrize (z 0) p.1.1) (q, t) :=
    AnalyticAt.comp (g := R.transversal.parametrize (z 0))
      (f := fun p : (ℝ × ℝ) × ℝ => p.1.1) (x := (q, t))
      (R.transversal.analyticAt_section (z 0) q.1) (analyticAt_fst.comp analyticAt_fst)
  have hinput : AnalyticAt ℝ
      (fun p : (ℝ × ℝ) × ℝ => ((p.1.2, R.transversal.parametrize (z 0) p.1.1), p.2)) (q, t) :=
    ((analyticAt_snd.comp analyticAt_fst).prod hsec).prod analyticAt_snd
  exact AnalyticAt.comp (g := R.flow)
    (f := fun p : (ℝ × ℝ) × ℝ => ((p.1.2, R.transversal.parametrize (z 0) p.1.1), p.2))
    (x := (q, t)) (R.flow_analytic _ ⟨hq, ht⟩) hinput

/-- The normal velocity is continuous at every point of the reference compact time fiber. -/
theorem continuousAt_normalVelocity (R : AnalyticRotationReturn V z T) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (2 * T)) : ContinuousAt R.normalVelocity ((0, 0), t) := by
  have hmem : ((0 : ℝ), R.transversal.parametrize (z 0) 0) ∈ R.domain := by simpa using R.domain_base
  have hF := R.analyticAt_trajectoryFamily (q := ((0, 0) : ℝ × ℝ)) hmem ht
  have hinput : AnalyticAt ℝ
      (fun p : (ℝ × ℝ) × ℝ => (p.1.2, R.trajectoryFamily p)) ((0, 0), t) :=
    (analyticAt_snd.comp analyticAt_fst).prod hF
  have hfield : AnalyticAt ℝ
      (fun p : (ℝ × ℝ) × ℝ => (rotate V p.1.2).toFun (R.trajectoryFamily p)) ((0, 0), t) :=
    AnalyticAt.comp (g := fun p : ℝ × Plane => (rotate V p.1).toFun p.2)
      (f := fun p : (ℝ × ℝ) × ℝ => (p.1.2, R.trajectoryFamily p))
      (x := ((0, 0), t)) (analyticAt_rotation_family V _) hinput
  have hnormal : AnalyticAt ℝ
      (fun p : (ℝ × ℝ) × ℝ => R.transversal.normal ((rotate V p.1.2).toFun (R.trajectoryFamily p))) ((0, 0), t) :=
    (R.transversal.normal.analyticAt _).comp hfield
  have hproduct : AnalyticAt ℝ R.normalVelocity ((0, 0), t) := analyticAt_const.mul hnormal
  exact hproduct.continuousAt

/-- The normal velocity on the base parameter fiber is the oriented base velocity. -/
theorem normalVelocity_base (R : AnalyticRotationReturn V z T) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (2 * T)) :
    R.normalVelocity ((0, 0), t) =
      R.transversal.normal (V.toFun (z 0)) * R.transversal.normal (V.toFun (z t)) := by
  simp [normalVelocity, trajectoryFamily, R.flow_base t ht, rotate_toFun]

/-- The oriented normal coordinate has the stated time derivative on each trajectory segment. -/
theorem hasDerivAt_normalCoordinate_trajectory (R : AnalyticRotationReturn V z T)
    {q : ℝ × ℝ} {t : ℝ}
    (hq : (q.2, R.transversal.parametrize (z 0) q.1) ∈ R.domain)
    (ht : t ∈ Icc (0 : ℝ) (2 * T)) :
    HasDerivAt (fun s => R.normalCoordinate (R.trajectoryFamily (q, s)))
      (R.normalVelocity (q, t)) t := by
  have h := R.transversal.normal.hasFDerivAt.comp_hasDerivAt t
    ((R.flow_ode _ _ hq t ht).sub_const (z 0))
  simpa [normalCoordinate, normalVelocity, trajectoryFamily, Function.comp_def] using
    h.const_mul (R.transversal.normal (V.toFun (z 0)))

/-- Positive normal velocity gives strict monotonicity on any closed time subinterval. -/
theorem strictMonoOn_normalCoordinate (R : AnalyticRotationReturn V z T) {q : ℝ × ℝ}
    {a b : ℝ} (hq : (q.2, R.transversal.parametrize (z 0) q.1) ∈ R.domain)
    (hinterval : Icc a b ⊆ Icc (0 : ℝ) (2 * T))
    (hpos : ∀ t ∈ Icc a b, 0 < R.normalVelocity (q, t)) :
    StrictMonoOn (fun t => R.normalCoordinate (R.trajectoryFamily (q, t))) (Icc a b) := by
  have hd : ∀ t ∈ Icc a b, HasDerivAt
      (fun s => R.normalCoordinate (R.trajectoryFamily (q, s))) (R.normalVelocity (q, t)) t :=
    fun t ht => R.hasDerivAt_normalCoordinate_trajectory hq (hinterval ht)
  apply strictMonoOn_of_deriv_pos (convex_Icc a b)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
  intro t ht
  rw [(hd t (interior_subset ht)).deriv]
  exact hpos t (interior_subset ht)

end AnalyticRotationReturn

end Hilbert16.Rotation
