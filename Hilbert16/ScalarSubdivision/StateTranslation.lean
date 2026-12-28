import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableOperations
import Hilbert16.ScalarSubdivision.ScalarRestrictions
/-! # Constant state translations retaining exact physical scalar charts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A state bin is recentered without restricting the sign of its new
state. The physical clock and its velocity are unchanged.
Source: 09-subdivision.tex:276–289. -/
def stateTranslationPiece (P : ScalarIdentityPiece A) (center : ℝ) : ScalarIdentityPiece A where
  region := P.region
  region_fiber_open := P.region_fiber_open
  region_definable := P.region_definable
  coordinate x := P.coordinate x - (0, center)
  coordinate_analytic p z hz := (P.coordinate_analytic p z hz).sub analyticAt_const
  coordinate_definable j := by
    fin_cases j
    · simpa [Prod.fst_sub, Prod.snd_sub] using P.coordinate_definable 0
    · have hc := globallySubanalytic_polynomialGraphOn P.region_definable
        (MvPolynomial.C center)
      simpa [MvPolynomial.eval_C, Prod.fst_sub, Prod.snd_sub] using globallySubanalyticOn_signed_sub
        (by simpa using P.coordinate_definable 1) hc 1
  chart_regular p z hz := by
    have h := (P.coordinate_analytic p z hz).differentiableAt.hasFDerivAt.sub_const (0, center)
    rw [h.fderiv]
    exact P.chart_regular p z hz
  chart_injective p z hz w hw h := by
    apply P.chart_injective p hz hw
    apply Prod.ext
    · simpa only [Prod.fst_sub, sub_zero] using congrArg Prod.fst h
    · have hg := congrArg Prod.snd h
      simp only [Prod.snd_sub] at hg
      linarith
  positive_clock x hx := by simpa only [Prod.fst_sub, sub_zero] using P.positive_clock x hx
  scalar p q := P.scalar p (q + (0, center))
  clockVelocity := P.clockVelocity
  clock_velocity p z hz := by simpa only [Prod.fst_sub, sub_zero] using P.clock_velocity p z hz
  clock_nonzero := P.clock_nonzero
  field_identity p z hz := by
    have hP := (P.coordinate_analytic p z hz).differentiableAt.hasFDerivAt
    have hnew := hP.snd.sub_const center
    have hfield := P.field_identity p z hz
    rw [hP.snd.fderiv] at hfield
    simp only [sub_add_cancel, Prod.fst_sub, Prod.snd_sub, sub_zero]
    change (P.coordinate (Fin.append p (planeCoordinates z))).1 *
      fderiv ℝ (fun w => (P.coordinate (Fin.append p (planeCoordinates w))).2 - center) z
        ((A.field p).toFun z) = _
    rw [hnew.fderiv]
    exact hfield

theorem stateTranslationPiece_coordinate (P : ScalarIdentityPiece A) (center : ℝ)
    (x : Space (a + 2)) :
    (stateTranslationPiece P center).coordinate x =
      ((P.coordinate x).1, (P.coordinate x).2 - center) := by
  ext <;> simp [stateTranslationPiece, Prod.fst_sub, Prod.snd_sub]

theorem stateTranslationPiece_scalar (P : ScalarIdentityPiece A) (center t z : ℝ) (p : Space a) :
    (stateTranslationPiece P center).scalar p (t, z) = P.scalar p (t, z + center) := by
  change P.scalar p ((t, z) + (0, center)) = _
  simp only [Prod.mk_add_mk, add_zero]

#print axioms stateTranslationPiece

end Hilbert16.ScalarSubdivision
