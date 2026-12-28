import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.ConjAnalytic
import Hilbert16.TerminalAnnuli.GenAtlas
import Hilbert16.TerminalAnnuli.GenLayerArgs
import Hilbert16.TerminalAnnuli.L3Branch
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3FactorAnalytic
import Hilbert16.TerminalAnnuli.L3FactorDef
import Hilbert16.TerminalAnnuli.L3InverseUse
import Hilbert16.TerminalAnnuli.L3PathCalc
import Hilbert16.TerminalAnnuli.L3PathODE
import Hilbert16.TerminalAnnuli.L3PathPack
import Hilbert16.TerminalAnnuli.L3Recover
import Hilbert16.TerminalAnnuli.L3Slow
import Hilbert16.TerminalAnnuli.L3SlowStraight
import Hilbert16.TerminalAnnuli.L3StraightData
import Hilbert16.TerminalAnnuli.L3Straighten
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.LogRecovery
import Hilbert16.TerminalAnnuli.MixedField
/-!
# Letter values along actual straightened paths

At proposed endpoints whose letter values are the clock and the straightened
state of an actual path, the straightened slow amplitudes computed by the
letter are the straightened slow profiles of the path, the inverse slow
profile map recovers the original slow profiles, and the letter's orbit
average is the orbit average of the path at the left end.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric Hilbert16.AdditivePrimitives
open scoped ComplexConjugate

namespace L3Setup

variable {k r : ℕ} {S0 : Finset (Fin r)} (T : L3Setup k r S0)

/-- The state shift is real along the real slow curve inside the ball. -/
theorem stateShift_real (ord : Space k) (χ : Space r) (v : ℝ)
    (hw : slowCurve ord (slowRestrictR (S0 := S0) χ) T.D T.Ws v ∈
      ball (Fin.append T.o0 (0 : ComplexSpace S0.card)) T.δ) :
    stateShift T.F S0 T.D T.Ws (slowCurve ord (slowRestrictR (S0 := S0) χ) T.D T.Ws v) =
      ((stateShift T.F S0 T.D T.Ws
        (slowCurve ord (slowRestrictR (S0 := S0) χ) T.D T.Ws v)).re : ℂ) := by
  obtain ⟨-, -, -, -, -, hshsym, -, -⟩ := stateShift_facts T.F S0 T.c T.ρ T.ρ_pos T.room T.sym _
    T.hw0r T.center T.norm (fun i => by simp) T.D T.Ws
  have hr : conjV (slowCurve ord (slowRestrictR (S0 := S0) χ) T.D T.Ws v) =
      slowCurve ord (slowRestrictR (S0 := S0) χ) T.D T.Ws v := by
    unfold slowCurve; exact conjV_complexify _
  exact real_of_conj hr (hshsym _ hw)

/-- The straightened slow profiles of a path point, in real coordinates. -/
theorem straighten_slow_real (aq βq : Fin r → ℚ) (hβq : ∀ j, (βq j : ℝ) = T.β j)
    (ha0 : ∀ j ∈ S0, aq j = 0) (ord : Space k) (hord : complexify ord ∈ ball T.o0 (T.δ / 2))
    (χ : Space r) (θ v : ℝ)
    (hXs : ‖slowRestrict S0 (complexify (logTrajProfiles aq βq χ θ v))‖ ≤ T.δ / 2) :
    slowRestrict S0 (T.straighten (complexify ord) (complexify (logTrajProfiles aq βq χ θ v))) =
      complexify (fun s : Fin S0.card => χ ((S0.orderIsoOfFin rfl s).1) *
        Real.exp ((aq ((S0.orderIsoOfFin rfl s).1) : ℝ) * θ +
          (βq ((S0.orderIsoOfFin rfl s).1) : ℝ) * T.straightState ord χ v)) := by
  have hδ := T.δ_pos
  have hcurve := T.slowCurve_eq aq βq hβq ha0 ord χ θ v
  have hw : slowCurve ord (slowRestrictR (S0 := S0) χ) T.D T.Ws v ∈
      ball (Fin.append T.o0 (0 : ComplexSpace S0.card)) T.δ := by
    rw [hcurve]
    exact (append_mem_ball_iff _ _ _ _ hδ).mpr ⟨ball_subset_ball (by linarith) hord,
      by rw [mem_ball, dist_zero_right]; linarith [hXs]⟩
  have hreal := T.stateShift_real ord χ v hw
  rw [hcurve] at hreal
  funext s
  simp only [slowRestrict, straighten, complexify, logTrajProfiles]
  rw [hreal]
  simp only [straightState]
  rw [← hcurve]
  push_cast
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  rw [← hβq]
  push_cast
  ring

end L3Setup

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (G : GenAtlas P) (i : Fin G.count)
variable {nL nR r k : ℕ} {S0 : Finset (Fin r)}
variable (T : L3Setup k r S0) (L : LogLayerData nL nR S0.card r k) (aq : Fin r → ℚ)

/-- The letter's straightened slow amplitudes are the path's. -/
theorem gYsL_link (hτs : ∀ s, L.I.τ (.inr (.inr s)) = (S0.orderIsoOfFin rfl s).1)
    (y : Space (genParamCount G (k := k) (r := r) + 4)) (ord : Space k) (χ : Space r)
    (θL vL : ℝ) (hchi : gchi y = χ) (hΘL : gΘL i y = θL)
    (hΥL : gΥL i y = T.straightState ord χ vL) :
    gYsL G i L aq y = fun s : Fin S0.card => χ ((S0.orderIsoOfFin rfl s).1) *
        Real.exp ((aq ((S0.orderIsoOfFin rfl s).1) : ℝ) * θL +
          (L.I.β ((S0.orderIsoOfFin rfl s).1) : ℝ) * T.straightState ord χ vL) := by
  funext s
  simp only [gYsL, hchi, hΘL, hΥL, hτs]

/-- The letter's un-straightened slow amplitudes are the path's slow profiles. -/
theorem gXsL_link (hτs : ∀ s, L.I.τ (.inr (.inr s)) = (S0.orderIsoOfFin rfl s).1)
    (hβ : ∀ j, ((L.I.β j : ℚ) : ℝ) = T.β j) (ha0 : ∀ j ∈ S0, aq j = 0)
    (y : Space (genParamCount G (k := k) (r := r) + 4)) (ord : Space k) (χ : Space r)
    (θL vL : ℝ) (hord' : gord y = ord) (hchi : gchi y = χ) (hΘL : gΘL i y = θL)
    (hΥL : gΥL i y = T.straightState ord χ vL)
    (hord : complexify ord ∈ ball T.o0 (T.δ / 2))
    (hXs : ‖slowRestrict S0 (complexify (logTrajProfiles aq L.I.β χ θL vL))‖ ≤ T.δ / 2)
    (hY : ‖slowRestrict S0 (T.straighten (complexify ord)
      (complexify (logTrajProfiles aq L.I.β χ θL vL)))‖ < T.r0) :
    gXsL G i T L aq y = slowRestrict S0 (complexify (logTrajProfiles aq L.I.β χ θL vL)) := by
  have hYs := gYsL_link G i T L aq hτs y ord χ θL vL hchi hΘL hΥL
  have hstr := T.straighten_slow_real aq L.I.β hβ ha0 ord hord χ θL vL hXs
  have hrec := T.recover_slow (complexify ord) hord _ hXs hY
  unfold gXsL
  rw [hYs, hord', complexifyLinear_apply, complexifyLinear_apply, ← hstr]
  exact hrec

/-- The letter's straightened slow amplitudes, complexified. -/
theorem gYsL_complex (hτs : ∀ s, L.I.τ (.inr (.inr s)) = (S0.orderIsoOfFin rfl s).1)
    (hβ : ∀ j, ((L.I.β j : ℚ) : ℝ) = T.β j) (ha0 : ∀ j ∈ S0, aq j = 0)
    (y : Space (genParamCount G (k := k) (r := r) + 4)) (ord : Space k) (χ : Space r)
    (θL vL : ℝ) (hchi : gchi y = χ) (hΘL : gΘL i y = θL)
    (hΥL : gΥL i y = T.straightState ord χ vL)
    (hord : complexify ord ∈ ball T.o0 (T.δ / 2))
    (hXs : ‖slowRestrict S0 (complexify (logTrajProfiles aq L.I.β χ θL vL))‖ ≤ T.δ / 2) :
    complexifyLinear S0.card (gYsL G i L aq y) =
      slowRestrict S0 (T.straighten (complexify ord)
        (complexify (logTrajProfiles aq L.I.β χ θL vL))) := by
  rw [gYsL_link G i T L aq hτs y ord χ θL vL hchi hΘL hΥL, complexifyLinear_apply,
    T.straighten_slow_real aq L.I.β hβ ha0 ord hord χ θL vL hXs]

/-- The letter's orbit average is the path's orbit average at the left end. -/
theorem gBhat_link (hτs : ∀ s, L.I.τ (.inr (.inr s)) = (S0.orderIsoOfFin rfl s).1)
    (hβ : ∀ j, ((L.I.β j : ℚ) : ℝ) = T.β j) (ha0 : ∀ j ∈ S0, aq j = 0)
    (y : Space (genParamCount G (k := k) (r := r) + 4)) (ord : Space k) (χ : Space r)
    (θL vL : ℝ) (hord' : gord y = ord) (hchi : gchi y = χ) (hΘL : gΘL i y = θL)
    (hΥL : gΥL i y = T.straightState ord χ vL)
    (hord : complexify ord ∈ ball T.o0 (T.δ / 2))
    (hXs : ‖slowRestrict S0 (complexify (logTrajProfiles aq L.I.β χ θL vL))‖ ≤ T.δ / 2)
    (hY : ‖slowRestrict S0 (T.straighten (complexify ord)
      (complexify (logTrajProfiles aq L.I.β χ θL vL)))‖ < T.r0) :
    gBhat G i T L aq y = T.bAt ord χ vL := by
  have hYs := gYsL_link G i T L aq hτs y ord χ θL vL hchi hΘL hΥL
  have hstr := T.straighten_slow_real aq L.I.β hβ ha0 ord hord χ θL vL hXs
  have hrec := T.recover_slow (complexify ord) hord _ hXs hY
  have hX : gXsL G i T L aq y =
      slowRestrict S0 (complexify (logTrajProfiles aq L.I.β χ θL vL)) := by
    unfold gXsL
    rw [hYs, hord', complexifyLinear_apply, complexifyLinear_apply, ← hstr]
    exact hrec
  unfold gBhat L3Setup.bAt
  rw [hX, hord', complexifyLinear_apply, T.slowCurve_eq aq L.I.β hβ ha0 ord χ θL vL]

#print axioms gBhat_link

end Hilbert16.TerminalAnnuli
