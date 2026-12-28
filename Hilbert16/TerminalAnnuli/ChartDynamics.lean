import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.LogRecovery
/-!
# Chart dynamics along actual subarcs

Along a solution of the original field inside a prepared scalar piece, the
chart clock has derivative equal to the clock velocity and the chart state
satisfies the field identity. For a linear zero-time-power annulus this
gives `d log u = A₀ F(X) d log τ`.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The chart values along a curve, for the parameter of a field. -/
def chartAlong (P : ScalarIdentityPiece A) (V : PolynomialVectorField) (curve : ℝ → Plane)
    (s : ℝ) : Plane :=
  P.coordinate (Fin.append (A.parameter V) (planeCoordinates (curve s)))

theorem append_castAdd_param (p : Space a) (z : Plane) :
    (fun j : Fin a => (Fin.append p (planeCoordinates z) : Space (a + 2)) (Fin.castAdd 2 j)) = p := by
  funext j; simp

/-- Chart derivatives along a solution. -/
theorem chartAlong_hasDerivAt (P : ScalarIdentityPiece A) (V : PolynomialVectorField)
    (hV : V.DegreeLE d) (curve : ℝ → Plane) (s : ℝ)
    (hsol : HasDerivAt curve (V.toFun (curve s)) s)
    (hs : Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ P.region) :
    HasDerivAt (fun s => (chartAlong P V curve s).1)
      (P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s)))) s ∧
    HasDerivAt (fun s => (chartAlong P V curve s).2)
      (fderiv ℝ (fun w : Plane => (P.coordinate (Fin.append (A.parameter V)
        (planeCoordinates w))).2) (curve s) (V.toFun (curve s))) s := by
  set p := A.parameter V with hp
  have hg : AnalyticAt ℝ (fun w : Plane => P.coordinate (Fin.append p (planeCoordinates w)))
      (curve s) := P.coordinate_analytic p (curve s) hs
  have hg1 : DifferentiableAt ℝ
      (fun w : Plane => (P.coordinate (Fin.append p (planeCoordinates w))).1) (curve s) :=
    (analyticAt_fst.comp hg).differentiableAt
  have hg2 : DifferentiableAt ℝ
      (fun w : Plane => (P.coordinate (Fin.append p (planeCoordinates w))).2) (curve s) :=
    (analyticAt_snd.comp hg).differentiableAt
  have hrec : A.field p = V := A.recovery V hV
  constructor
  · have h := hg1.hasFDerivAt.comp_hasDerivAt s hsol
    rw [P.clock_velocity p (curve s) hs, hrec]
    exact h
  · exact hg2.hasFDerivAt.comp_hasDerivAt s hsol

/-- Logarithmic dynamics of a linear zero-time-power annulus along a solution. -/
theorem annulus_log_dynamics (P : ScalarIdentityPiece A) {ε : ℝ} (N : AnnulusForm P ε)
    (hm : N.statePower = 1) (hc : N.clockPower = 0) (V : PolynomialVectorField)
    (hV : V.DegreeLE d) (curve : ℝ → Plane) (s : ℝ)
    (hsol : HasDerivAt curve (V.toFun (curve s)) s)
    (hs : Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ P.region) :
    HasDerivAt (fun s => Real.log (chartAlong P V curve s).1)
      (P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) /
        (chartAlong P V curve s).1) s ∧
    P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) /
        (chartAlong P V curve s).1 ≠ 0 ∧
    HasDerivAt (fun s => Real.log (chartAlong P V curve s).2)
      (N.amplitude (A.parameter V) * N.factor.value (A.parameter V)
        (N.profiles.value (A.parameter V) (chartAlong P V curve s).1
          (chartAlong P V curve s).2) 0 *
        (P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) /
          (chartAlong P V curve s).1)) s := by
  obtain ⟨hτd, hud⟩ := chartAlong_hasDerivAt P V hV curve s hsol hs
  set x := Fin.append (A.parameter V) (planeCoordinates (curve s)) with hx
  have hτpos : 0 < (chartAlong P V curve s).1 := P.positive_clock x hs
  have hupos : 0 < (chartAlong P V curve s).2 := N.positive_state x hs
  have hcv : P.clockVelocity x ≠ 0 := P.clock_nonzero x hs
  refine ⟨hτd.log hτpos.ne', div_ne_zero hcv hτpos.ne', ?_⟩
  have hlog := hud.log hupos.ne'
  convert hlog using 1
  -- the field identity in annulus form
  have hp : (fun j => x (Fin.castAdd 2 j)) = A.parameter V := by
    rw [hx]; funext j; simp
  have hid := N.identity x hs
  simp only at hid
  rw [hp, Prod.mk.eta, hm, hc] at hid
  simp only [Rat.cast_zero, Real.rpow_eq_pow, Real.rpow_zero, mul_one, zpow_one] at hid
  have hfi := P.field_identity (A.parameter V) (curve s) hs
  simp only at hfi
  rw [← hx, A.recovery V hV, hid] at hfi
  have hτx : (chartAlong P V curve s).1 = (P.coordinate x).1 := rfl
  have hux : (chartAlong P V curve s).2 = (P.coordinate x).2 := rfl
  rw [hux] at hupos
  rw [hτx] at hτpos
  rw [hτx, hux]
  field_simp
  linear_combination -hfi

/-- Profile values at positive clocks and states are exponentials of logs. -/
theorem profiles_value_eq_exp (X : ScalarProfiles a) (p : Space a) (τ u : ℝ)
    (hτ : 0 < τ) (hu : 0 < u) (j : Fin X.count) :
    X.value p τ u j = X.coefficient j p *
      Real.exp ((X.clockPower j : ℝ) * Real.log τ + (X.statePower j : ℝ) * Real.log u) := by
  simp only [ScalarProfiles.value, Real.rpow_eq_pow]
  rw [Real.rpow_def_of_pos hτ, Real.rpow_def_of_pos hu, mul_assoc, ← Real.exp_add]
  congr 2
  ring

#print axioms chartAlong_hasDerivAt
#print axioms annulus_log_dynamics
#print axioms profiles_value_eq_exp

end Hilbert16.TerminalAnnuli
