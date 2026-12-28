import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.PhysicalRadiusCuts
import Hilbert16.ScalarSubdivision.SignedShear
/-! # State reflection of actual physical scalar charts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

def stateReflection (q : Plane) : Plane := (q.1, -q.2)

theorem stateReflection_involutive : Function.Involutive stateReflection := by
  intro q
  simp [stateReflection]

theorem stateReflection_stateReflection (q : Plane) : stateReflection (stateReflection q) = q :=
  stateReflection_involutive q

def stateReflectionLinear : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))

theorem stateReflection_hasFDerivAt (q : Plane) :
    HasFDerivAt stateReflection stateReflectionLinear q :=
  (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).neg

theorem stateReflectionLinear_bijective : Function.Bijective stateReflectionLinear :=
  stateReflection_involutive.bijective

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Reflection retains the original physical region and clock velocity,
and negates the field at the reflected state.
Source: 09-subdivision.tex:158–174,403–419. -/
def stateReflectionPiece (P : ScalarIdentityPiece A) : ScalarIdentityPiece A where
  region := P.region
  region_fiber_open := P.region_fiber_open
  region_definable := P.region_definable
  coordinate x := stateReflection (P.coordinate x)
  coordinate_analytic p z hz :=
    (analyticAt_fst.comp (P.coordinate_analytic p z hz)).prod
      (analyticAt_snd.comp (P.coordinate_analytic p z hz)).neg
  coordinate_definable j := by
    fin_cases j
    · exact P.coordinate_definable 0
    · simpa [stateReflection] using globallySubanalyticOn_const_mul
        (by simpa using P.coordinate_definable 1) (-1)
  chart_regular p z hz := by
    have hP := (P.coordinate_analytic p z hz).differentiableAt.hasFDerivAt
    have h := (stateReflection_hasFDerivAt (P.coordinate (Fin.append p (planeCoordinates z)))).comp z hP
    simp only [Function.comp_def] at h
    rw [h.fderiv]
    exact stateReflectionLinear_bijective.comp (P.chart_regular p z hz)
  chart_injective p z hz w hw h :=
    P.chart_injective p hz hw (stateReflection_involutive.injective h)
  positive_clock := P.positive_clock
  scalar p q := -P.scalar p (stateReflection q)
  clockVelocity := P.clockVelocity
  clock_velocity := P.clock_velocity
  clock_nonzero := P.clock_nonzero
  field_identity p z hz := by
    have hP := (P.coordinate_analytic p z hz).differentiableAt.hasFDerivAt
    have hfield := P.field_identity p z hz
    have hnew := hP.snd.neg
    change HasFDerivAt (fun w => -(P.coordinate (Fin.append p (planeCoordinates w))).2) _ z at hnew
    change (P.coordinate (Fin.append p (planeCoordinates z))).1 *
      fderiv ℝ (fun w => -(P.coordinate (Fin.append p (planeCoordinates w))).2) z
        ((A.field p).toFun z) = _
    rw [hnew.fderiv]
    rw [hP.snd.fderiv] at hfield
    simp only [ContinuousLinearMap.comp_apply, neg_apply] at *
    rw [stateReflection_stateReflection]
    linear_combination -hfield

theorem stateReflectionPiece_coordinate (P : ScalarIdentityPiece A) (x : Space (a + 2)) :
    (stateReflectionPiece P).coordinate x = ((P.coordinate x).1, -(P.coordinate x).2) := rfl

theorem stateReflectionPiece_scalar (P : ScalarIdentityPiece A) (p : Space a) (τ u : ℝ) :
    (stateReflectionPiece P).scalar p (τ, u) = -P.scalar p (τ, -u) := rfl

#print axioms stateReflectionPiece

end Hilbert16.ScalarSubdivision
