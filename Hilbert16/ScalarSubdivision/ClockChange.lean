import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.DefinableOperations
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.SignedClock
/-! # Physical scalar charts after a change of Euler center -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

structure ClockChangeDomain (P : ScalarIdentityPiece A) (c : Space a → ℝ) (σ : ℝ) where
  region : Set (Space (a + 2))
  subset : region ⊆ P.region
  fiber_open : ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ region}
  definable : GloballySubanalytic region
  center_definable : GloballySubanalyticOn region (fun x => c (fun i => x (Fin.castAdd 2 i)))
  positive_clock : ∀ x ∈ region, 0 < σ * ((P.coordinate x).1 - c (fun i => x (Fin.castAdd 2 i)))

def clockChangeCoordinate (P : ScalarIdentityPiece A) (c : Space a → ℝ)
    (σ : ℝ) (x : Space (a + 2)) : Plane :=
  signedClock (c (fun i => x (Fin.castAdd 2 i))) σ (P.coordinate x)

theorem clockChangeCoordinate_append (P : ScalarIdentityPiece A)
    (c : Space a → ℝ) (σ : ℝ) (p : Space a) (z : Plane) :
    clockChangeCoordinate P c σ (Fin.append p (planeCoordinates z)) =
      signedClock (c p) σ (P.coordinate (Fin.append p (planeCoordinates z))) := by
  simp only [clockChangeCoordinate, Fin.append_left]

def clockChangeScalar (P : ScalarIdentityPiece A) (c : Space a → ℝ)
    (σ : ℝ) (p : Space a) (q : Plane) : ℝ :=
  σ * q.1 / (signedClockInverse (c p) σ q).1 *
    P.scalar p (signedClockInverse (c p) σ q)

/-- The physical clock velocity changes by its orientation sign, while
the Euler scalar field changes by the ratio of the two clocks.
Source: 09-subdivision.tex:78–105. -/
def clockChangePiece (P : ScalarIdentityPiece A) (c : Space a → ℝ)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (D : ClockChangeDomain P c σ) :
    ScalarIdentityPiece A where
  region := D.region
  region_fiber_open := D.fiber_open
  region_definable := D.definable
  coordinate := clockChangeCoordinate P c σ
  coordinate_analytic p := by
    simp only [clockChangeCoordinate_append]
    intro z hz
    exact (signedClock_analyticAt (c p) σ _).comp
      (P.coordinate_analytic p z (D.subset hz))
  coordinate_definable j := by
    fin_cases j
    · have hold : GloballySubanalyticOn D.region (fun x => (P.coordinate x).1) := by
        simpa using globallySubanalyticOn_mono (P.coordinate_definable 0) D.definable D.subset
      simpa [clockChangeCoordinate, signedClock] using
        globallySubanalyticOn_signed_sub hold D.center_definable σ
    · simpa [clockChangeCoordinate, signedClock] using
        globallySubanalyticOn_mono (P.coordinate_definable 1) D.definable D.subset
  chart_regular p z hz := by
    simp only [clockChangeCoordinate_append]
    have hP := (P.coordinate_analytic p z (D.subset hz)).differentiableAt.hasFDerivAt
    have hnew := (signedClock_hasFDerivAt (c p) σ _).comp z hP
    simp only [Function.comp_def] at hnew
    rw [hnew.fderiv]
    exact (signedClockLinear_bijective hσ).comp (P.chart_regular p z (D.subset hz))
  chart_injective p := by
    intro z hz w hw h
    simp only [clockChangeCoordinate_append] at h
    exact P.chart_injective p (D.subset hz) (D.subset hw)
      ((signedClock_bijective (c p) hσ).injective h)
  positive_clock := D.positive_clock
  scalar := clockChangeScalar P c σ
  clockVelocity x := σ * P.clockVelocity x
  clock_velocity p z hz := by
    simp only [clockChangeCoordinate_append]
    have hP := (P.coordinate_analytic p z (D.subset hz)).differentiableAt.hasFDerivAt
    have hnew := ((signedClock_hasFDerivAt (c p) σ _).comp z hP).fst
    simp only [Function.comp_def, signedClock] at hnew ⊢
    rw [hnew.fderiv, P.clock_velocity p z (D.subset hz), hP.fst.fderiv]
    rfl
  clock_nonzero x hx := mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num)
    (P.clock_nonzero x (D.subset hx))
  field_identity p z hz := by
    let φ : Plane → Plane := fun w => P.coordinate (Fin.append p (planeCoordinates w))
    have hP : HasFDerivAt φ (fderiv ℝ φ z) z :=
      (P.coordinate_analytic p z (D.subset hz)).differentiableAt.hasFDerivAt
    have hfield := P.field_identity p z (D.subset hz)
    rw [hP.snd.fderiv] at hfield
    change (φ z).1 * ((fderiv ℝ φ z) ((A.field p).toFun z)).2 =
      P.clockVelocity (Fin.append p (planeCoordinates z)) * P.scalar p (φ z) at hfield
    have hnew := ((signedClock_hasFDerivAt (c p) σ (φ z)).comp z hP).snd
    simp only [Function.comp_def, φ] at hnew
    simp only [clockChangeCoordinate_append]
    rw [hnew.fderiv, clockChangeScalar, signedClock_leftInverse (c p) hσ (φ z)]
    have hq : (φ z).1 ≠ 0 := ne_of_gt (P.positive_clock _ (D.subset hz))
    have h := signedClock_field_identity (c := c p) hσ hq hfield
    rw [(signedClock_hasFDerivAt (c p) σ (φ z)).fderiv] at h
    exact h

theorem clockChangePiece_scalar (P : ScalarIdentityPiece A) (c : Space a → ℝ)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (D : ClockChangeDomain P c σ)
    (p : Space a) (q : Plane) :
    (clockChangePiece P c hσ D).scalar p (signedClock (c p) σ q) =
      (q.1 - c p) / q.1 * P.scalar p q := by
  change clockChangeScalar P c σ p (signedClock (c p) σ q) = _
  rw [clockChangeScalar, signedClock_leftInverse (c p) hσ q, signedClock_multiplier _ hσ]

#print axioms clockChangePiece
#print axioms clockChangePiece_scalar

end Hilbert16.ScalarSubdivision
