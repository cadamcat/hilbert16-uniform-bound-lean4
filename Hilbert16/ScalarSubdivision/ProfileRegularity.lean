import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.ScalarRestrictions
/-! # Definability and physical continuity of scalar profile arguments -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem scalarParameterFunction_definable (P : ScalarIdentityPiece A)
    {B : Set (Space a)} {b : Space a → ℝ} (hb : GloballySubanalyticOn B b)
    (hbase : ∀ x ∈ P.region, (fun k => x (Fin.castAdd 2 k)) ∈ B) :
    GloballySubanalyticOn P.region (fun x => b (fun k => x (Fin.castAdd 2 k))) := by
  have h := globallySubanalyticOn_polynomial_preimage hb
    (fun k => MvPolynomial.X (Fin.castAdd 2 k))
  simp only [MvPolynomial.eval_X] at h
  exact globallySubanalyticOn_mono h P.region_definable hbase

theorem scalarProfiles_value_definable (P : ScalarIdentityPiece A) (X : ScalarProfiles a)
    (hcoeff : ∀ k, GloballySubanalyticOn P.region
      (fun x => X.coefficient k (fun i => x (Fin.castAdd 2 i))))
    (hstate : ∀ x ∈ P.region, 0 < (P.coordinate x).2) (k : Fin X.count) :
    GloballySubanalyticOn P.region (fun x =>
      X.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 (P.coordinate x).2 k) := by
  have ht : GloballySubanalyticOn P.region (fun x => (P.coordinate x).1) := by
    simpa using P.coordinate_definable 0
  have hu : GloballySubanalyticOn P.region (fun x => (P.coordinate x).2) := by
    simpa using P.coordinate_definable 1
  exact globallySubanalyticOn_mul (globallySubanalyticOn_mul (hcoeff k)
    (globallySubanalyticOn_rpow_rat ht (fun x hx => (P.positive_clock x hx).le) (X.clockPower k)))
      (globallySubanalyticOn_rpow_rat hu (fun x hx => (hstate x hx).le) (X.statePower k))

theorem scalarProfiles_value_continuous (P : ScalarIdentityPiece A) (X : ScalarProfiles a)
    (hstate : ∀ x ∈ P.region, 0 < (P.coordinate x).2) (p : Space a) :
    ContinuousOn (fun z : Plane => X.value p
      (P.coordinate (Fin.append p (planeCoordinates z))).1
      (P.coordinate (Fin.append p (planeCoordinates z))).2)
      {z | Fin.append p (planeCoordinates z) ∈ P.region} := by
  intro z hz
  apply continuousWithinAt_pi.mpr
  intro k
  have ht : ContinuousAt (fun w : Plane =>
      (P.coordinate (Fin.append p (planeCoordinates w))).1) z :=
    (P.coordinate_analytic p z hz).continuousAt.fst
  have hu : ContinuousAt (fun w : Plane =>
      (P.coordinate (Fin.append p (planeCoordinates w))).2) z :=
    (P.coordinate_analytic p z hz).continuousAt.snd
  have htp := ht.rpow_const (p := (X.clockPower k : ℝ))
    (Or.inl (ne_of_gt (P.positive_clock _ hz)))
  have hup := hu.rpow_const (p := (X.statePower k : ℝ))
    (Or.inl (ne_of_gt (hstate _ hz)))
  simp only [ScalarProfiles.value, Real.rpow_eq_pow]
  exact ((continuousAt_const.mul htp).mul hup).continuousWithinAt

theorem scalarProfileArguments_definable {n : ℕ} (P : ScalarIdentityPiece A)
    (ordinary : Space a → Space n) (X : ScalarProfiles a)
    (hordinary : ∀ k, GloballySubanalyticOn P.region
      (fun x => ordinary (fun i => x (Fin.castAdd 2 i)) k))
    (hcoeff : ∀ k, GloballySubanalyticOn P.region
      (fun x => X.coefficient k (fun i => x (Fin.castAdd 2 i))))
    (hstate : ∀ x ∈ P.region, 0 < (P.coordinate x).2) (k : Fin (n + X.count)) :
    GloballySubanalyticOn P.region (fun x =>
      Fin.append (ordinary (fun i => x (Fin.castAdd 2 i)))
        (X.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 (P.coordinate x).2) k) := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simpa only [Fin.append_left] using hordinary k
  · simpa only [Fin.append_right] using scalarProfiles_value_definable P X hcoeff hstate k

theorem scalarProfileArguments_continuous {n : ℕ} (P : ScalarIdentityPiece A)
    (ordinary : Space a → Space n) (X : ScalarProfiles a)
    (hstate : ∀ x ∈ P.region, 0 < (P.coordinate x).2) (p : Space a) :
    ContinuousOn (fun z : Plane => Fin.append (ordinary p)
      (X.value p (P.coordinate (Fin.append p (planeCoordinates z))).1
        (P.coordinate (Fin.append p (planeCoordinates z))).2))
      {z | Fin.append p (planeCoordinates z) ∈ P.region} := by
  intro z hz
  apply continuousWithinAt_pi.mpr
  intro k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simpa only [Fin.append_left] using
      (continuousWithinAt_const : ContinuousWithinAt (fun _ : Plane => ordinary p k) _ z)
  · simpa only [Fin.append_right] using
      (continuousWithinAt_pi.mp (scalarProfiles_value_continuous P X hstate p z hz) k)

#print axioms scalarParameterFunction_definable
#print axioms scalarProfiles_value_definable
#print axioms scalarProfiles_value_continuous
#print axioms scalarProfileArguments_definable
#print axioms scalarProfileArguments_continuous

end Hilbert16.ScalarSubdivision
