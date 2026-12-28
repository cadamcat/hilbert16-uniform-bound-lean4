import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.DefinableArithmetic
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.DefinableComplexProducts
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.MovingCenter
/-! # Scalar charts after an affine change of the state

The state is recentered at a parameter-only point and divided by a fixed
positive scale. The clock and its physical velocity are unchanged, and the
new scalar is the old scalar at the recentered state divided by the scale.
Source: 09-subdivision.tex:158–174,365–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A definable open subregion on which a parameter-only center is definable. -/
structure AffineStateDomain (P : ScalarIdentityPiece A) (c : Space a → ℝ) where
  region : Set (Space (a + 2))
  subset : region ⊆ P.region
  fiber_open : ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ region}
  definable : GloballySubanalytic region
  center_definable : GloballySubanalyticOn region (fun x => c (fun i => x (Fin.castAdd 2 i)))

/-- The chart `(τ, (z - c p) / s)`. -/
def affineStateCoordinate (P : ScalarIdentityPiece A) (c : Space a → ℝ) (s : ℝ)
    (x : Space (a + 2)) : Plane :=
  ((P.coordinate x).1, ((P.coordinate x).2 - c (fun i => x (Fin.castAdd 2 i))) / s)

/-- The scalar of the affine chart. -/
def affineStateScalar (P : ScalarIdentityPiece A) (c : Space a → ℝ) (s : ℝ)
    (p : Space a) (q : Plane) : ℝ :=
  P.scalar p (q.1, c p + s * q.2) / s

theorem affineStateCoordinate_append (P : ScalarIdentityPiece A) (c : Space a → ℝ) (s : ℝ)
    (p : Space a) (z : Plane) :
    affineStateCoordinate P c s (Fin.append p (planeCoordinates z)) =
      ((P.coordinate (Fin.append p (planeCoordinates z))).1,
        ((P.coordinate (Fin.append p (planeCoordinates z))).2 - c p) / s) := by
  simp only [affineStateCoordinate, Fin.append_left]

/-- The affine map of the plane used by the chart. -/
def affinePlaneMap (c s : ℝ) (q : Plane) : Plane := (q.1, (q.2 - c) / s)

/-- Its derivative. -/
def affinePlaneLinear (s : ℝ) : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (s⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem affinePlaneLinear_apply (s : ℝ) (v : Plane) :
    affinePlaneLinear s v = (v.1, s⁻¹ * v.2) := rfl

theorem affinePlaneMap_hasFDerivAt (c s : ℝ) (q : Plane) :
    HasFDerivAt (affinePlaneMap c s) (affinePlaneLinear s) q := by
  have h : affinePlaneMap c s = fun q => affinePlaneLinear s q + (0, -c / s) := by
    funext q
    simp only [affinePlaneMap, affinePlaneLinear_apply, Prod.mk_add_mk, add_zero]
    congr 1
    ring
  rw [h]
  exact (affinePlaneLinear s).hasFDerivAt.add_const _

theorem affinePlaneMap_analyticAt (c s : ℝ) (q : Plane) :
    AnalyticAt ℝ (affinePlaneMap c s) q := by
  have h : affinePlaneMap c s = fun q => affinePlaneLinear s q + (0, -c / s) := by
    funext q
    simp only [affinePlaneMap, affinePlaneLinear_apply, Prod.mk_add_mk, add_zero]
    congr 1
    ring
  rw [h]
  exact ((affinePlaneLinear s).analyticAt q).add analyticAt_const

theorem affinePlaneLinear_bijective {s : ℝ} (hs : s ≠ 0) :
    Function.Bijective (affinePlaneLinear s) := by
  constructor
  · intro v w h
    simp only [affinePlaneLinear_apply, Prod.mk.injEq] at h
    exact Prod.ext h.1 (by simpa [hs] using h.2)
  · intro v
    refine ⟨(v.1, s * v.2), ?_⟩
    simp only [affinePlaneLinear_apply]
    rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]

/-- The affine state chart as a scalar identity piece. -/
def affineStatePiece (P : ScalarIdentityPiece A) (c : Space a → ℝ) {s : ℝ} (hs : 0 < s)
    (D : AffineStateDomain P c) : ScalarIdentityPiece A where
  region := D.region
  region_fiber_open := D.fiber_open
  region_definable := D.definable
  coordinate := affineStateCoordinate P c s
  coordinate_analytic p := by
    intro z hz
    simp only [affineStateCoordinate_append]
    change AnalyticAt ℝ (affinePlaneMap (c p) s ∘
      (fun w : Plane => P.coordinate (Fin.append p (planeCoordinates w)))) z
    exact (affinePlaneMap_analyticAt (c p) s _).comp (P.coordinate_analytic p z (D.subset hz))
  coordinate_definable j := by
    fin_cases j
    · simpa [affineStateCoordinate] using
        globallySubanalyticOn_mono (P.coordinate_definable 0) D.definable D.subset
    · have hstate : GloballySubanalyticOn D.region (fun x => (P.coordinate x).2) := by
        simpa using globallySubanalyticOn_mono (P.coordinate_definable 1) D.definable D.subset
      have h := globallySubanalyticOn_mul (globallySubanalyticOn_sub hstate D.center_definable)
        (Hilbert16.Preparation.GloballySubanalyticOn.const D.definable s⁻¹)
      simpa [affineStateCoordinate, div_eq_mul_inv] using h
  chart_regular p z hz := by
    simp only [affineStateCoordinate_append]
    have hP := (P.coordinate_analytic p z (D.subset hz)).differentiableAt.hasFDerivAt
    have hnew := (affinePlaneMap_hasFDerivAt (c p) s _).comp z hP
    change Function.Bijective (fderiv ℝ (affinePlaneMap (c p) s ∘
      (fun w : Plane => P.coordinate (Fin.append p (planeCoordinates w)))) z)
    rw [hnew.fderiv]
    exact (affinePlaneLinear_bijective hs.ne').comp (P.chart_regular p z (D.subset hz))
  chart_injective p := by
    intro z hz w hw h
    simp only [affineStateCoordinate_append, Prod.mk.injEq] at h
    refine P.chart_injective p (D.subset hz) (D.subset hw) (Prod.ext h.1 ?_)
    have h2 := h.2
    field_simp at h2
    linarith
  positive_clock x hx := P.positive_clock x (D.subset hx)
  scalar := affineStateScalar P c s
  clockVelocity := P.clockVelocity
  clock_velocity p z hz := by
    simpa only [affineStateCoordinate_append] using P.clock_velocity p z (D.subset hz)
  clock_nonzero x hx := P.clock_nonzero x (D.subset hx)
  field_identity p z hz := by
    let φ : Plane → Plane := fun w => P.coordinate (Fin.append p (planeCoordinates w))
    have hP : HasFDerivAt φ (fderiv ℝ φ z) z :=
      (P.coordinate_analytic p z (D.subset hz)).differentiableAt.hasFDerivAt
    have hclock := P.clock_velocity p z (D.subset hz)
    have hfield := P.field_identity p z (D.subset hz)
    rw [hP.fst.fderiv] at hclock
    rw [hP.snd.fderiv] at hfield
    change P.clockVelocity (Fin.append p (planeCoordinates z)) =
      ((fderiv ℝ φ z) ((A.field p).toFun z)).1 at hclock
    change (φ z).1 * ((fderiv ℝ φ z) ((A.field p).toFun z)).2 =
      P.clockVelocity (Fin.append p (planeCoordinates z)) * P.scalar p (φ z) at hfield
    simp only [affineStateCoordinate_append]
    have hnew := ((affinePlaneMap_hasFDerivAt (c p) s _).comp z hP).snd
    change HasFDerivAt (fun w => (affinePlaneMap (c p) s (φ w)).2) _ z at hnew
    change (φ z).1 * (fderiv ℝ (fun w => (affinePlaneMap (c p) s (φ w)).2) z
        ((A.field p).toFun z)) =
      P.clockVelocity (Fin.append p (planeCoordinates z)) *
        affineStateScalar P c s p ((φ z).1, ((φ z).2 - c p) / s)
    rw [hnew.fderiv]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_snd',
      affinePlaneLinear_apply, affineStateScalar]
    have hstate : c p + s * (((φ z).2 - c p) / s) = (φ z).2 := by
      field_simp
      ring
    rw [hstate, Prod.mk.eta]
    have hs' : s ≠ 0 := hs.ne'
    field_simp
    linear_combination hfield

end Hilbert16.TerminalModels
