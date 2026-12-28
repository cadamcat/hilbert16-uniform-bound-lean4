import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.StateScalingGeometry
/-! # Actual physical scalar charts with a moving state scale -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

structure StateScalingDomain (P : ScalarIdentityPiece A) (s : Space a → ℝ → ℝ) where
  region : Set (Space (a + 2))
  subset : region ⊆ P.region
  fiber_open : ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ region}
  definable : GloballySubanalytic region
  scale_analytic : ∀ p z, Fin.append p (planeCoordinates z) ∈ region →
    AnalyticAt ℝ (s p) (P.coordinate (Fin.append p (planeCoordinates z))).1
  scale_definable : GloballySubanalyticOn region
    (fun x => s (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1)
  scale_nonzero : ∀ x ∈ region, s (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 ≠ 0

def stateScalingCoordinate (P : ScalarIdentityPiece A) (s : Space a → ℝ → ℝ)
    (x : Space (a + 2)) : Plane :=
  stateScaling (s (fun i => x (Fin.castAdd 2 i))) (P.coordinate x)

theorem stateScalingCoordinate_append (P : ScalarIdentityPiece A) (s : Space a → ℝ → ℝ)
    (p : Space a) (z : Plane) :
    stateScalingCoordinate P s (Fin.append p (planeCoordinates z)) =
      stateScaling (s p) (P.coordinate (Fin.append p (planeCoordinates z))) := by
  simp only [stateScalingCoordinate, Fin.append_left]

def stateScalingScalar (P : ScalarIdentityPiece A) (s : Space a → ℝ → ℝ)
    (p : Space a) (q : Plane) : ℝ :=
  P.scalar p (stateScalingInverse (s p) q) / s p q.1 - q.1 * deriv (s p) q.1 / s p q.1 * q.2

/-- The physical clock stays fixed. The scalar field retains the exact
logarithmic derivative of the state scale.
Source: 09-subdivision.tex:271–280. -/
def stateScalingPiece (P : ScalarIdentityPiece A) (s : Space a → ℝ → ℝ)
    (D : StateScalingDomain P s) : ScalarIdentityPiece A where
  region := D.region
  region_fiber_open := D.fiber_open
  region_definable := D.definable
  coordinate := stateScalingCoordinate P s
  coordinate_analytic p z hz := by
    simp only [stateScalingCoordinate_append]
    apply AnalyticAt.comp (f := fun w : Plane => P.coordinate (Fin.append p (planeCoordinates w)))
      (stateScaling_analyticAt (D.scale_analytic p z hz) ?_)
      (P.coordinate_analytic p z (D.subset hz))
    simpa only [Fin.append_left] using D.scale_nonzero _ hz
  coordinate_definable j := by
    fin_cases j
    · simpa [stateScalingCoordinate, stateScaling] using
        globallySubanalyticOn_mono (P.coordinate_definable 0) D.definable D.subset
    · have hstate : GloballySubanalyticOn D.region (fun x => (P.coordinate x).2) := by
        simpa using globallySubanalyticOn_mono (P.coordinate_definable 1) D.definable D.subset
      exact globallySubanalyticOn_div hstate D.scale_definable
  chart_regular p z hz := by
    simp only [stateScalingCoordinate_append]
    have hP := (P.coordinate_analytic p z (D.subset hz)).differentiableAt.hasFDerivAt
    have hs : s p (P.coordinate (Fin.append p (planeCoordinates z))).1 ≠ 0 := by
      simpa only [Fin.append_left] using D.scale_nonzero _ hz
    have hS := stateScaling_hasFDerivAt (D.scale_analytic p z hz).differentiableAt hs
    have hnew := hS.comp z hP
    simp only [Function.comp_def] at hnew
    rw [hnew.fderiv]
    exact (stateScalingLinear_bijective hs _).comp (P.chart_regular p z (D.subset hz))
  chart_injective p z hz w hw h := by
    simp only [stateScalingCoordinate_append] at h
    have hsz : s p (P.coordinate (Fin.append p (planeCoordinates z))).1 ≠ 0 := by
      simpa only [Fin.append_left] using D.scale_nonzero _ hz
    have hsw : s p (P.coordinate (Fin.append p (planeCoordinates w))).1 ≠ 0 := by
      simpa only [Fin.append_left] using D.scale_nonzero _ hw
    apply P.chart_injective p (D.subset hz) (D.subset hw)
    exact (stateScaling_leftInverse _ _ hsz).symm.trans
      ((congrArg (stateScalingInverse (s p)) h).trans (stateScaling_leftInverse _ _ hsw))
  positive_clock x hx := P.positive_clock x (D.subset hx)
  scalar := stateScalingScalar P s
  clockVelocity := P.clockVelocity
  clock_velocity p z hz := P.clock_velocity p z (D.subset hz)
  clock_nonzero x hx := P.clock_nonzero x (D.subset hx)
  field_identity p z hz := by
    let φ : Plane → Plane := fun w => P.coordinate (Fin.append p (planeCoordinates w))
    have hP : HasFDerivAt φ (fderiv ℝ φ z) z :=
      (P.coordinate_analytic p z (D.subset hz)).differentiableAt.hasFDerivAt
    have hs : s p (φ z).1 ≠ 0 := by
      simpa only [Fin.append_left] using D.scale_nonzero _ hz
    have hS := stateScaling_hasFDerivAt (D.scale_analytic p z hz).differentiableAt hs
    have hclock := P.clock_velocity p z (D.subset hz)
    have hfield := P.field_identity p z (D.subset hz)
    rw [hP.fst.fderiv] at hclock
    rw [hP.snd.fderiv] at hfield
    change P.clockVelocity (Fin.append p (planeCoordinates z)) =
      ((fderiv ℝ φ z) ((A.field p).toFun z)).1 at hclock
    change (φ z).1 * ((fderiv ℝ φ z) ((A.field p).toFun z)).2 =
      P.clockVelocity (Fin.append p (planeCoordinates z)) * P.scalar p (φ z) at hfield
    have hnew := (hS.comp z hP).snd
    simp only [Function.comp_def, φ] at hnew
    simp only [stateScalingCoordinate_append]
    rw [hnew.fderiv]
    change (φ z).1 *
      (stateScalingLinear (s p (φ z).1) ((φ z).2 * deriv (s p) (φ z).1 / (s p (φ z).1) ^ 2)
        ((fderiv ℝ φ z) ((A.field p).toFun z))).2 =
      P.clockVelocity (Fin.append p (planeCoordinates z)) *
        stateScalingScalar P s p (stateScaling (s p) (φ z))
    rw [stateScalingScalar, stateScaling_leftInverse _ _ hs]
    have h := stateScaling_field_identity (D.scale_analytic p z hz).differentiableAt hs
      hclock.symm hfield
    rw [(stateScaling_hasFDerivAt (D.scale_analytic p z hz).differentiableAt hs).fderiv] at h
    exact h

theorem stateScalingPiece_scalar (P : ScalarIdentityPiece A) (s : Space a → ℝ → ℝ)
    (D : StateScalingDomain P s) (p : Space a) (q : Plane) (hs : s p q.1 ≠ 0) :
    (stateScalingPiece P s D).scalar p (stateScaling (s p) q) =
      P.scalar p q / s p q.1 - q.1 * deriv (s p) q.1 / s p q.1 * (q.2 / s p q.1) := by
  change stateScalingScalar P s p (stateScaling (s p) q) = _
  rw [stateScalingScalar, stateScaling_leftInverse _ _ hs]
  rfl

#print axioms stateScalingPiece
#print axioms stateScalingPiece_scalar

end Hilbert16.ScalarSubdivision
