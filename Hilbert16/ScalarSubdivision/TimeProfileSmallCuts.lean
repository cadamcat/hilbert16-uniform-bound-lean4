import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.AnalyticRoomCuts
import Hilbert16.ScalarSubdivision.ContactBaselineDomains
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.TerminalStateProfiles
/-! # Actual open definable cuts for pure-time profile smallness -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

def timeProfileArguments (P : ScalarIdentityPiece A) (X : ScalarProfiles a)
    (x : Space (a + 2)) : Space X.count :=
  X.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1

theorem timeProfileArguments_definable (P : ScalarIdentityPiece A) (X : ScalarProfiles a)
    (hcoefficient : ∀ k, GloballySubanalyticOn P.region
      (fun x => X.coefficient k (fun j => x (Fin.castAdd 2 j)))) (k : Fin X.count) :
    GloballySubanalyticOn P.region (fun x => timeProfileArguments P X x k) := by
  have ht : GloballySubanalyticOn P.region (fun x => (P.coordinate x).1) := by
    simpa using P.coordinate_definable 0
  have hp := globallySubanalyticOn_rpow_rat ht
    (fun x hx => (P.positive_clock x hx).le) (X.clockPower k)
  simpa only [timeProfileArguments, ScalarProfiles.value, Real.rpow_eq_pow, Real.one_rpow, mul_one] using
    globallySubanalyticOn_mul (hcoefficient k) hp

theorem timeProfileArguments_fiber_continuous (P : ScalarIdentityPiece A)
    (X : ScalarProfiles a) (p : Space a) :
    ContinuousOn (fun z : Plane => timeProfileArguments P X (Fin.append p (planeCoordinates z)))
      {z | Fin.append p (planeCoordinates z) ∈ P.region} := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro k
  have ht := (P.coordinate_analytic p z hz).continuousAt.fst
  have hr := ht.rpow_const (p := (X.clockPower k : ℝ))
    (Or.inl (ne_of_gt (P.positive_clock _ hz)))
  have hc : ContinuousAt (fun _ : Plane => X.coefficient k p) z := continuousAt_const
  have hm : ContinuousAt (fun w : Plane => X.coefficient k p *
      Real.rpow (P.coordinate (Fin.append p (planeCoordinates w))).1 (X.clockPower k : ℝ)) z :=
    hc.mul hr
  simpa only [timeProfileArguments, ScalarProfiles.value, Fin.append_left,
    Real.rpow_eq_pow, Real.one_rpow, mul_one] using
    hm

def timeProfileSmallPiece (P : ScalarIdentityPiece A) (X : ScalarProfiles a)
    (hcoefficient : ∀ k, GloballySubanalyticOn P.region
      (fun x => X.coefficient k (fun j => x (Fin.castAdd 2 j))))
    (δ : ℝ) (hδ : 0 < δ) : ScalarIdentityPiece A :=
  argumentRoomPiece P (timeProfileArguments P X)
    (timeProfileArguments_definable P X hcoefficient)
    (timeProfileArguments_fiber_continuous P X) 0 δ hδ

theorem timeProfileSmallPiece_mem_iff (P : ScalarIdentityPiece A) (X : ScalarProfiles a)
    (hcoefficient : ∀ k, GloballySubanalyticOn P.region
      (fun x => X.coefficient k (fun j => x (Fin.castAdd 2 j))))
    (δ : ℝ) (hδ : 0 < δ) (x : Space (a + 2)) :
    x ∈ (timeProfileSmallPiece P X hcoefficient δ hδ).region ↔
      x ∈ P.region ∧ ‖timeProfileArguments P X x‖ < δ := by
  change (x ∈ P.region ∧ complexify (timeProfileArguments P X x) ∈ Metric.ball 0 δ) ↔ _
  rw [Metric.mem_ball, dist_zero_right, norm_complexify_eq]

theorem timeProfileSmallPiece_coefficient_definable (P : ScalarIdentityPiece A) (X : ScalarProfiles a)
    (hcoefficient : ∀ k, GloballySubanalyticOn P.region
      (fun x => X.coefficient k (fun j => x (Fin.castAdd 2 j))))
    (δ : ℝ) (hδ : 0 < δ) (k : Fin X.count) :
    GloballySubanalyticOn (timeProfileSmallPiece P X hcoefficient δ hδ).region
      (fun x => X.coefficient k (fun j => x (Fin.castAdd 2 j))) :=
  globallySubanalyticOn_mono (hcoefficient k)
    (timeProfileSmallPiece P X hcoefficient δ hδ).region_definable (fun _ hx => hx.1)

#print axioms timeProfileArguments_definable
#print axioms timeProfileArguments_fiber_continuous
#print axioms timeProfileSmallPiece
#print axioms timeProfileSmallPiece_mem_iff
#print axioms timeProfileSmallPiece_coefficient_definable

end Hilbert16.ScalarSubdivision
