import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.AnalyticRoomCuts
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
import Hilbert16.ScalarSubdivision.StateProfileArguments
/-! # Actual terminal arguments with pure-time profiles -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn)

variable {d a n : ℕ} {A : PolynomialFieldFamily d a}

def terminalStateArguments (P : ScalarIdentityPiece A) (ordinary : Space a → Space n)
    (X : ScalarProfiles a) (x : Space (a + 2)) : Space (n + X.count + 1) :=
  let p := fun j => x (Fin.castAdd 2 j)
  stateProfileArguments (ordinary p) (X.value p (P.coordinate x).1 1) (P.coordinate x).2

theorem terminalStateArguments_definable (P : ScalarIdentityPiece A)
    (ordinary : Space a → Space n) (X : ScalarProfiles a)
    (hordinary : ∀ k, GloballySubanalyticOn P.region (fun x => ordinary (fun j => x (Fin.castAdd 2 j)) k))
    (hcoefficient : ∀ k, GloballySubanalyticOn P.region
      (fun x => X.coefficient k (fun j => x (Fin.castAdd 2 j))))
    (k : Fin (n + X.count + 1)) :
    GloballySubanalyticOn P.region (fun x => terminalStateArguments P ordinary X x k) := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simpa only [terminalStateArguments, stateProfileArguments, Fin.append_left] using hordinary k
    · have ht : GloballySubanalyticOn P.region (fun x => (P.coordinate x).1) := by
        simpa using P.coordinate_definable 0
      have hp := globallySubanalyticOn_rpow_rat ht (fun x hx => (P.positive_clock x hx).le) (X.clockPower k)
      simpa only [terminalStateArguments, stateProfileArguments, Fin.append_left, Fin.append_right,
        ScalarProfiles.value, Real.rpow_eq_pow, Real.one_rpow, mul_one] using globallySubanalyticOn_mul (hcoefficient k) hp
  · have hs : GloballySubanalyticOn P.region (fun x => (P.coordinate x).2) := by
      simpa using P.coordinate_definable 1
    simpa only [terminalStateArguments, stateProfileArguments, Fin.append_right] using hs

/-- Coefficients and ordinary arguments are constant on each physical
parameter fiber; the actual clock supplies continuity of every rational
time profile. Source: 09-subdivision.tex:384–401. -/
theorem terminalStateArguments_fiber_continuous (P : ScalarIdentityPiece A)
    (ordinary : Space a → Space n) (X : ScalarProfiles a) (p : Space a) :
    ContinuousOn (fun z : Plane => terminalStateArguments P ordinary X (Fin.append p (planeCoordinates z)))
      {z | Fin.append p (planeCoordinates z) ∈ P.region} := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simp only [terminalStateArguments, stateProfileArguments, Fin.append_left]
      exact continuousAt_const
    · have ht := (P.coordinate_analytic p z hz).continuousAt.fst
      have hpos := P.positive_clock (Fin.append p (planeCoordinates z)) hz
      have hc : ContinuousAt (fun _ : Plane => X.coefficient k p) z := continuousAt_const
      have hr : ContinuousAt (fun w : Plane =>
          Real.rpow (P.coordinate (Fin.append p (planeCoordinates w))).1 (X.clockPower k : ℝ)) z := by
        simpa only [Real.rpow_eq_pow] using
          ht.rpow_const (p := (X.clockPower k : ℝ)) (Or.inl (ne_of_gt hpos))
      have hm : ContinuousAt (fun w : Plane => X.coefficient k p *
          Real.rpow (P.coordinate (Fin.append p (planeCoordinates w))).1 (X.clockPower k : ℝ)) z :=
        hc.mul hr
      simpa only [terminalStateArguments, stateProfileArguments, Fin.append_left, Fin.append_right,
        ScalarProfiles.value, Real.rpow_eq_pow, Real.one_rpow, mul_one] using hm
  · simpa only [terminalStateArguments, stateProfileArguments, Fin.append_right] using
      (P.coordinate_analytic p z hz).continuousAt.snd

theorem ScalarProfiles.pureTime_value (X : ScalarProfiles a) (hpure : ∀ j, X.statePower j = 0)
    (p : Space a) (τ z : ℝ) : X.value p τ z = X.value p τ 1 := by
  funext j
  simp only [ScalarProfiles.value, hpure j, Rat.cast_zero, Real.rpow_eq_pow, Real.rpow_zero]

#print axioms terminalStateArguments_definable
#print axioms terminalStateArguments_fiber_continuous
#print axioms ScalarProfiles.pureTime_value

end Hilbert16.ScalarSubdivision
