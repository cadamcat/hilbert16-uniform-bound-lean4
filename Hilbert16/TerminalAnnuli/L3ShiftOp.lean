import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.ConjAnalytic
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3GenAtlas
import Hilbert16.TerminalAnnuli.L3InverseUse
import Hilbert16.TerminalAnnuli.L3PathODE
import Hilbert16.TerminalAnnuli.L3Slow
import Hilbert16.TerminalAnnuli.L3SlowStraight
import Hilbert16.TerminalAnnuli.L3StraightData
import Hilbert16.TerminalAnnuli.L3Straighten
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.RealOps
/-!
# The straightened-state shift as one bounded analytic operation

For a straightening cell, the state shift is analytic on the uniform ball
of radius `δ` about the real basepoint. Its real part is therefore one
bounded analytic operation of radius `δ / 2`, and the straightened chart
state is the logarithmic state plus that operation applied to the real
slow-curve point.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric
open scoped ComplexConjugate

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (C : LogChartAtlas P) {k r : ℕ} {S0 : Finset (Fin r)}
variable (T : L3Setup k r S0)

/-- The real part of the straightening center. -/
def o0Real : Space k := fun i => (T.o0 i).re

/-- The real preimage of the straightening basepoint. -/
def w0Real : Space (k + S0.card) := Fin.append (o0Real T) 0

theorem complexify_o0Real : complexify (o0Real T) = T.o0 := by
  funext i
  have h := congrFun T.o0_real i
  simp only [conjV] at h
  have him : (T.o0 i).im = 0 := by
    have h2 := congrArg Complex.im h
    simp only [Complex.conj_im] at h2
    linarith
  simp only [complexify, o0Real]
  apply Complex.ext
  · simp
  · simp [him]

theorem complexify_w0Real : complexify (w0Real T) = Fin.append T.o0 0 := by
  have e : w0Real T = Fin.append (o0Real T) 0 := rfl
  have e2 : complexify (0 : Space S0.card) = 0 := by
    funext i
    simp [complexify]
  rw [e, complexify_append, complexify_o0Real, e2]

/-- The state shift is analytic on the uniform ball about the real basepoint. -/
theorem shiftAnalytic : AnalyticOnNhd ℂ (stateShift T.F S0 T.D T.Ws)
    (ball (complexify (w0Real T)) T.δ) := by
  have hw0r : conjV (Fin.append T.o0 (0 : ComplexSpace S0.card)) =
      Fin.append T.o0 0 := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun s => ?_) i
    · have h := congrFun T.o0_real l
      simpa [conjV] using h
    · simp [conjV]
  obtain ⟨hAn, _, _, _, _, _, _, _⟩ := stateShift_facts T.F S0 T.c T.ρ T.ρ_pos
    T.room T.sym _ hw0r T.center T.norm (fun i => by simp) T.D T.Ws
  have eU : ball (Fin.append T.o0 (0 : ComplexSpace S0.card))
      (straightRadius T.F T.ρ) = ball (complexify (w0Real T)) T.δ := by
    rw [complexify_w0Real, show T.δ = straightRadius T.F T.ρ from rfl]
  rw [eU] at hAn
  exact hAn

/-- The straightening shift as one bounded analytic operation. -/
def shiftOp : BoundedAnalyticOperation (k + S0.card) :=
  reOp (stateShift T.F S0 T.D T.Ws) (w0Real T) (T.δ / 2)
    (by linarith [T.δ_pos]) (by
      have h2 : 2 * (T.δ / 2) = T.δ := by ring
      rw [h2]
      exact shiftAnalytic T)

/-- The real slow-curve point of the straightened state. -/
def shiftReal (j : Fin C.count)
    (x : Space (l3ParamCount C (k := k) (r := r) + 2)) : Space (k + S0.card) :=
  Fin.append (ordBlk x) (fun s =>
    L3Setup.slowRestrictR (S0 := S0) (chiBlk x) s *
      Real.exp (slowBeta S0 T.D T.Ws s * C.state j (cpt x)))

theorem shiftpt_eq (j : Fin C.count)
    (x : Space (l3ParamCount C (k := k) (r := r) + 2)) :
    shiftpt T j x = complexify (shiftReal C T j x) := by
  simp only [shiftpt, slowCurve, shiftReal, slowBeta]

theorem shiftOp_value (j : Fin C.count)
    (x : Space (l3ParamCount C (k := k) (r := r) + 2)) :
    (shiftOp T).value (shiftReal C T j x) =
      (stateShift T.F S0 T.D T.Ws (shiftpt T j x)).re := by
  simp only [shiftOp, reOp_value, ← shiftpt_eq]

theorem l3state_eq (j : Fin C.count)
    (x : Space (l3ParamCount C (k := k) (r := r) + 2)) :
    l3state T j x = C.state j (cpt x) + (shiftOp T).value (shiftReal C T j x) := by
  rw [shiftOp_value]
  rfl

#print axioms shiftOp
#print axioms l3state_eq

end Hilbert16.TerminalAnnuli
