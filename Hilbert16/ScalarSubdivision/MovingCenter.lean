import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.DefinableOperations
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.SignedShear
/-! # Physical scalar charts after signed moving-center translation -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The domain conditions are imposed on physical fibers, allowing the
parameter set to have smaller dimension. Source: 09-subdivision.tex:158–174. -/
structure MovingCenterDomain (P : ScalarIdentityPiece A)
    (c : Space a → ℝ → ℝ) (σ : ℝ) where
  region : Set (Space (a + 2))
  subset : region ⊆ P.region
  fiber_open : ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ region}
  definable : GloballySubanalytic region
  center_analytic : ∀ p z, Fin.append p (planeCoordinates z) ∈ region →
    AnalyticAt ℝ (c p) (P.coordinate (Fin.append p (planeCoordinates z))).1
  center_definable : GloballySubanalyticOn region
    (fun x => c (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1)
  positive_state : ∀ x ∈ region,
    0 < σ * ((P.coordinate x).2 - c (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1)

def movingCenterCoordinate (P : ScalarIdentityPiece A) (c : Space a → ℝ → ℝ)
    (σ : ℝ) (x : Space (a + 2)) : Plane :=
  signedShear (c (fun i => x (Fin.castAdd 2 i))) σ (P.coordinate x)

theorem movingCenterCoordinate_append (P : ScalarIdentityPiece A)
    (c : Space a → ℝ → ℝ) (σ : ℝ) (p : Space a) (z : Plane) :
    movingCenterCoordinate P c σ (Fin.append p (planeCoordinates z)) =
      signedShear (c p) σ (P.coordinate (Fin.append p (planeCoordinates z))) := by
  simp only [movingCenterCoordinate, Fin.append_left]

def movingCenterScalar (P : ScalarIdentityPiece A) (c : Space a → ℝ → ℝ)
    (σ : ℝ) (p : Space a) (q : Plane) : ℝ :=
  σ * P.scalar p (signedShearInverse (c p) σ q) - σ * q.1 * deriv (c p) q.1

/-- The translated piece retains the physical clock velocity and the full
derivative of the moving center in its exact scalar field.
Source: 09-subdivision.tex:164–174. -/
def movingCenterPiece (P : ScalarIdentityPiece A) (c : Space a → ℝ → ℝ)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (D : MovingCenterDomain P c σ) :
    ScalarIdentityPiece A where
  region := D.region
  region_fiber_open := D.fiber_open
  region_definable := D.definable
  coordinate := movingCenterCoordinate P c σ
  coordinate_analytic p := by
    simp only [movingCenterCoordinate_append]
    intro z hz
    change AnalyticAt ℝ (signedShear (c p) σ ∘
      (fun w : Plane => P.coordinate (Fin.append p (planeCoordinates w)))) z
    exact AnalyticAt.comp (f := fun w : Plane => P.coordinate (Fin.append p (planeCoordinates w)))
      (signedShear_analyticAt σ (D.center_analytic p z hz))
      (P.coordinate_analytic p z (D.subset hz))
  coordinate_definable j := by
    fin_cases j
    · simpa [movingCenterCoordinate, signedShear] using
        globallySubanalyticOn_mono (P.coordinate_definable 0) D.definable D.subset
    · have hstate : GloballySubanalyticOn D.region (fun x => (P.coordinate x).2) := by
        simpa using globallySubanalyticOn_mono (P.coordinate_definable 1) D.definable D.subset
      simpa [movingCenterCoordinate, signedShear] using
        globallySubanalyticOn_signed_sub hstate D.center_definable σ
  chart_regular p z hz := by
    simp only [movingCenterCoordinate_append]
    have hP := (P.coordinate_analytic p z (D.subset hz)).differentiableAt.hasFDerivAt
    have hS := signedShear_hasFDerivAt (σ := σ) (D.center_analytic p z hz).differentiableAt
    have hnew := hS.comp z hP
    simp only [Function.comp_def] at hnew
    rw [hnew.fderiv]
    exact (signedShearLinear_bijective hσ _).comp (P.chart_regular p z (D.subset hz))
  chart_injective p := by
    intro z hz w hw h
    simp only [movingCenterCoordinate_append] at h
    exact P.chart_injective p (D.subset hz) (D.subset hw)
      ((signedShear_bijective (c p) hσ).injective h)
  positive_clock x hx := P.positive_clock x (D.subset hx)
  scalar := movingCenterScalar P c σ
  clockVelocity := P.clockVelocity
  clock_velocity p z hz := by
    simpa only [movingCenterCoordinate_append, signedShear] using
      P.clock_velocity p z (D.subset hz)
  clock_nonzero x hx := P.clock_nonzero x (D.subset hx)
  field_identity p z hz := by
    let φ : Plane → Plane := fun w => P.coordinate (Fin.append p (planeCoordinates w))
    have hP : HasFDerivAt φ (fderiv ℝ φ z) z :=
      (P.coordinate_analytic p z (D.subset hz)).differentiableAt.hasFDerivAt
    have hS := signedShear_hasFDerivAt (σ := σ) (D.center_analytic p z hz).differentiableAt
    have hclock := P.clock_velocity p z (D.subset hz)
    have hfield := P.field_identity p z (D.subset hz)
    rw [hP.fst.fderiv] at hclock
    rw [hP.snd.fderiv] at hfield
    change P.clockVelocity (Fin.append p (planeCoordinates z)) =
      ((fderiv ℝ φ z) ((A.field p).toFun z)).1 at hclock
    change (φ z).1 * ((fderiv ℝ φ z) ((A.field p).toFun z)).2 =
      P.clockVelocity (Fin.append p (planeCoordinates z)) * P.scalar p (φ z) at hfield
    simp only [movingCenterCoordinate_append]
    have hnew := (hS.comp z hP).snd
    simp only [Function.comp_def, φ] at hnew
    rw [hnew.fderiv]
    change (φ z).1 *
      (signedShearLinear σ (deriv (c p) (φ z).1)
        ((fderiv ℝ φ z) ((A.field p).toFun z))).2 =
      P.clockVelocity (Fin.append p (planeCoordinates z)) *
        movingCenterScalar P c σ p (signedShear (c p) σ (φ z))
    rw [movingCenterScalar, signedShear_leftInverse (c p) hσ (φ z)]
    simp only [signedShearLinear_apply, signedShear]
    rw [← hclock]
    linear_combination σ * hfield

theorem movingCenterPiece_positive_state (P : ScalarIdentityPiece A)
    (c : Space a → ℝ → ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (D : MovingCenterDomain P c σ) (x : Space (a + 2)) (hx : x ∈ D.region) :
    0 < ((movingCenterPiece P c hσ D).coordinate x).2 := D.positive_state x hx

#print axioms movingCenterPiece
#print axioms movingCenterPiece_positive_state

end Hilbert16.ScalarSubdivision
