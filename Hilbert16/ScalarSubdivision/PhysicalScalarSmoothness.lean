import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.ScalarSubdivision.ActualScalarDefinability
/-! # Smoothness of the actual scalar field on physical fibers -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Filter Hilbert16.Blueprint
open scoped Topology ContDiff

theorem polynomialVectorField_contDiff (V : PolynomialVectorField) :
    ContDiff ℝ ∞ V.toFun := by
  have hc (i : Fin 2) (z : Plane) :
      AnalyticAt ℝ (fun w : Plane => if i = 0 then w.1 else w.2) z := by
    by_cases hi : i = 0
    · simpa only [hi, ite_true] using (analyticAt_fst : AnalyticAt ℝ Prod.fst z)
    · simpa only [hi, ite_false] using (analyticAt_snd : AnalyticAt ℝ Prod.snd z)
  have hP (z : Plane) := AnalyticAt.aeval_mvPolynomial (fun i => hc i z) V.P
  have hQ (z : Plane) := AnalyticAt.aeval_mvPolynomial (fun i => hc i z) V.Q
  apply contDiff_iff_contDiffAt.mpr
  intro z
  change ContDiffAt ℝ ∞ (fun x : Plane =>
    (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then x.1 else x.2) V.P,
      MvPolynomial.eval (fun i : Fin 2 => if i = 0 then x.1 else x.2) V.Q)) z
  exact ((hP z).prod (hQ z)).contDiffAt

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The actual scalar identity expresses the field as a quotient of
smooth physical derivatives with nonzero clock divisor. This applies to
every actual scalar chart. Source: 09-subdivision.tex:78–105,355–363. -/
theorem ScalarIdentityPiece.actual_scalar_contDiffAt (P : ScalarIdentityPiece A)
    (p : Space a) {z : Plane} (hz : Fin.append p (planeCoordinates z) ∈ P.region) :
    ContDiffAt ℝ ∞ (fun w : Plane =>
      P.scalar p (P.coordinate (Fin.append p (planeCoordinates w)))) z := by
  let g : Plane → Plane := fun w => P.coordinate (Fin.append p (planeCoordinates w))
  have hg : ContDiffAt ℝ ∞ g z := (P.coordinate_analytic p z hz).contDiffAt
  have hV := (polynomialVectorField_contDiff (A.field p)).contDiffAt (x := z)
  have ht := (hg.fst.fderiv_right (m := ∞) (by simp)).clm_apply hV
  have hu := (hg.snd.fderiv_right (m := ∞) (by simp)).clm_apply hV
  have hne : fderiv ℝ (fun w => (g w).1) z ((A.field p).toFun z) ≠ 0 := by
    rw [← P.clock_velocity p z hz]
    exact P.clock_nonzero _ hz
  have hquot := (hg.fst.mul hu).div ht hne
  apply hquot.congr_of_eventuallyEq
  filter_upwards [(P.region_fiber_open p).mem_nhds hz] with w hw
  have hscalar := P.field_identity p w hw
  dsimp only at hscalar
  rw [P.clock_velocity p w hw] at hscalar
  have hclock := P.clock_nonzero _ hw
  rw [P.clock_velocity p w hw] at hclock
  dsimp only [g] at hquot ⊢
  exact (eq_div_iff hclock).mpr (by simpa only [mul_comm] using hscalar.symm)

#print axioms polynomialVectorField_contDiff
#print axioms ScalarIdentityPiece.actual_scalar_contDiffAt

end Hilbert16.ScalarSubdivision
