import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.PhysicalDirectionalDerivatives
/-! # Definability forced by the actual scalar field identity -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn)

theorem globallySubanalyticOn_eqOn {n : ℕ} {U : Set (Space n)} {f g : Space n → ℝ}
    (hf : GloballySubanalyticOn U f) (hfg : EqOn f g U) : GloballySubanalyticOn U g := by
  unfold GloballySubanalyticOn at hf ⊢
  convert hf using 1
  ext q
  apply and_congr_right
  intro hq
  rw [hfg hq]

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem physicalFieldDerivative_append (f : Space (a + 2) → ℝ) (p : Space a) (z : Plane)
    (hf : DifferentiableAt ℝ (fun w => f (Fin.append p (planeCoordinates w))) z) :
    physicalFieldDerivative (A := A) f (Fin.append p (planeCoordinates z)) =
      fderiv ℝ (fun w => f (Fin.append p (planeCoordinates w))) z ((A.field p).toFun z) := by
  unfold physicalFieldDerivative
  simp_rw [physicalAffineLine_append]
  have hline : HasDerivAt (fun t : ℝ => z + t • (A.field p).toFun z) ((A.field p).toFun z) 0 := by
    simpa only [id_eq, one_smul] using
      (((hasDerivAt_id (0 : ℝ)).smul_const ((A.field p).toFun z)).const_add z)
  have houter : HasFDerivAt (fun w => f (Fin.append p (planeCoordinates w)))
      (fderiv ℝ (fun w => f (Fin.append p (planeCoordinates w))) z)
      (z + (0 : ℝ) • (A.field p).toFun z) := by simpa using hf.hasFDerivAt
  have h := houter.comp_hasDerivAt 0 hline
  simpa only [zero_smul, add_zero, Function.comp_def] using h.deriv

theorem ScalarIdentityPiece.physical_clock_derivative (P : ScalarIdentityPiece A)
    {x : Space (a + 2)} (hx : x ∈ P.region) :
    physicalFieldDerivative (A := A) (fun q => (P.coordinate q).1) x = P.clockVelocity x := by
  let p : Space a := fun j => x (Fin.castAdd 2 j)
  let z : Plane := (x (Fin.natAdd a 0), x (Fin.natAdd a 1))
  have heq : Fin.append p (planeCoordinates z) = x := physicalTuple_reconstruction x
  have hz : Fin.append p (planeCoordinates z) ∈ P.region := by rwa [heq]
  have h := physicalFieldDerivative_append (A := A) (fun q => (P.coordinate q).1) p z
    (analyticAt_fst.comp (P.coordinate_analytic p z hz)).differentiableAt
  calc
    _ = fderiv ℝ (fun w => (P.coordinate (Fin.append p (planeCoordinates w))).1) z
        ((A.field p).toFun z) := by simpa only [heq] using h
    _ = P.clockVelocity x := by simpa only [heq] using (P.clock_velocity p z hz).symm

/-- The frozen field identity determines the actual scalar value by two
physical derivatives and a nonzero clock divisor.
Source: 09-subdivision.tex:78–105,407–419. -/
theorem ScalarIdentityPiece.actual_scalar_eq (P : ScalarIdentityPiece A)
    {x : Space (a + 2)} (hx : x ∈ P.region) :
    P.scalar (fun j => x (Fin.castAdd 2 j)) (P.coordinate x) =
      (P.coordinate x).1 * physicalFieldDerivative (A := A) (fun q => (P.coordinate q).2) x /
        P.clockVelocity x := by
  let p : Space a := fun j => x (Fin.castAdd 2 j)
  let z : Plane := (x (Fin.natAdd a 0), x (Fin.natAdd a 1))
  have heq : Fin.append p (planeCoordinates z) = x := physicalTuple_reconstruction x
  have hz : Fin.append p (planeCoordinates z) ∈ P.region := by rwa [heq]
  have h := physicalFieldDerivative_append (A := A) (fun q => (P.coordinate q).2) p z
    (analyticAt_snd.comp (P.coordinate_analytic p z hz)).differentiableAt
  have hphysical : physicalFieldDerivative (A := A) (fun q => (P.coordinate q).2) x =
      fderiv ℝ (fun w => (P.coordinate (Fin.append p (planeCoordinates w))).2) z
        ((A.field p).toFun z) := by simpa only [heq] using h
  have hfield := P.field_identity p z hz
  change (P.coordinate (Fin.append p (planeCoordinates z))).1 *
    fderiv ℝ (fun w => (P.coordinate (Fin.append p (planeCoordinates w))).2) z
      ((A.field p).toFun z) = P.clockVelocity (Fin.append p (planeCoordinates z)) *
        P.scalar p (P.coordinate (Fin.append p (planeCoordinates z))) at hfield
  rw [← hphysical, heq] at hfield
  apply (eq_div_iff (P.clock_nonzero x hx)).mpr
  exact (mul_comm _ _).trans hfield.symm

theorem ScalarIdentityPiece.clockVelocity_definable (P : ScalarIdentityPiece A) :
    GloballySubanalyticOn P.region P.clockVelocity := by
  have hdef : GloballySubanalyticOn P.region (fun q => (P.coordinate q).1) := by
    simpa using P.coordinate_definable 0
  have h := physicalFieldDerivative_definable P (fun q => (P.coordinate q).1) hdef
    (fun p z hz => analyticAt_fst.comp (P.coordinate_analytic p z hz))
  exact globallySubanalyticOn_eqOn h (fun x hx => ScalarIdentityPiece.physical_clock_derivative P hx)

/-- Every arbitrary actual scalar chart has definable physical scalar
values, even though its raw scalar function has no separate definability
field in the chart record. Source: 09-subdivision.tex:407–419,454–460. -/
theorem ScalarIdentityPiece.actual_scalar_definable (P : ScalarIdentityPiece A) :
    GloballySubanalyticOn P.region
      (fun x => P.scalar (fun j => x (Fin.castAdd 2 j)) (P.coordinate x)) := by
  have hclock : GloballySubanalyticOn P.region (fun q => (P.coordinate q).1) := by
    simpa using P.coordinate_definable 0
  have hstate : GloballySubanalyticOn P.region (fun q => (P.coordinate q).2) := by
    simpa using P.coordinate_definable 1
  have hderiv := physicalFieldDerivative_definable P (fun q => (P.coordinate q).2) hstate
    (fun p z hz => analyticAt_snd.comp (P.coordinate_analytic p z hz))
  have h := globallySubanalyticOn_div (globallySubanalyticOn_mul hclock hderiv)
    (ScalarIdentityPiece.clockVelocity_definable P)
  exact globallySubanalyticOn_eqOn h (fun x hx => (ScalarIdentityPiece.actual_scalar_eq P hx).symm)

#print axioms physicalFieldDerivative_append
#print axioms ScalarIdentityPiece.physical_clock_derivative
#print axioms ScalarIdentityPiece.actual_scalar_eq
#print axioms ScalarIdentityPiece.clockVelocity_definable
#print axioms ScalarIdentityPiece.actual_scalar_definable

end Hilbert16.ScalarSubdivision
