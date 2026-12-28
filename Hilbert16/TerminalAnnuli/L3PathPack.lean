import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.ConjAnalytic
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3FactorDef
import Hilbert16.TerminalAnnuli.L3FactorField
import Hilbert16.TerminalAnnuli.L3InverseUse
import Hilbert16.TerminalAnnuli.L3PathCalc
import Hilbert16.TerminalAnnuli.L3PathIdent
import Hilbert16.TerminalAnnuli.L3PathODE
import Hilbert16.TerminalAnnuli.L3Recover
import Hilbert16.TerminalAnnuli.L3Slow
import Hilbert16.TerminalAnnuli.L3SlowStraight
import Hilbert16.TerminalAnnuli.L3StraightData
import Hilbert16.TerminalAnnuli.L3Straighten
import Hilbert16.TerminalAnnuli.LogRecovery
/-!
# The straightened path law with a constant slope

Along a logarithmic state path whose slow profiles stay in the straightening
ball, the orbit average is constant (its derivative along the slow curve is
the torus Euler derivative of an invariant function), so the straightened
state solves the straightened logarithmic equation with the single slope
`A / b`, where `b` is the orbit average at the left end.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.AdditivePrimitives

namespace L3Setup

variable {k r : ℕ} {S0 : Finset (Fin r)} (T : L3Setup k r S0)

/-- The orbit average is constant along a state path in the straightening ball. -/
theorem avg_const_on_path (ord : Space k) (χ : Space r) (W W' : ℝ → ℝ) {θL θR : ℝ}
    (hW : ∀ θ ∈ Icc θL θR, HasDerivAt W (W' θ) θ)
    (hU : ∀ θ ∈ Icc θL θR, slowCurve ord (slowRestrictR (S0 := S0) χ) T.D T.Ws (W θ) ∈
      ball (Fin.append T.o0 (0 : ComplexSpace S0.card)) T.δ) :
    ∀ θ ∈ Icc θL θR,
      straightAvg (slowWeights T.Ws) (fun w => (slowFactor T.F S0 w)⁻¹)
          (slowCurve ord (slowRestrictR (S0 := S0) χ) T.D T.Ws (W θ)) =
        straightAvg (slowWeights T.Ws) (fun w => (slowFactor T.F S0 w)⁻¹)
          (slowCurve ord (slowRestrictR (S0 := S0) χ) T.D T.Ws (W θL)) := by
  obtain ⟨hbA, hHA, hdec, hEb, -, -⟩ := T.straight_facts
  have hd : ∀ θ ∈ Icc θL θR, HasDerivAt (fun θ => straightAvg (slowWeights T.Ws)
      (fun w => (slowFactor T.F S0 w)⁻¹)
      (slowCurve ord (slowRestrictR (S0 := S0) χ) T.D T.Ws (W θ))) 0 θ := fun θ hθ =>
    (straight_path_derivs ord (slowRestrictR (S0 := S0) χ) T.D T.D_pos T.Ws hbA hHA hdec hEb
      W (W' θ) θ (hW θ hθ) (hU θ hθ)).1
  exact constant_of_has_deriv_right_zero
    (fun θ hθ => (hd θ hθ).continuousAt.continuousWithinAt)
    (fun θ hθ => (hd θ (Ico_subset_Icc_self hθ)).hasDerivWithinAt)

/-- The left orbit average (real part). -/
def bAt (ord : Space k) (χ : Space r) (v : ℝ) : ℝ :=
  (straightAvg (slowWeights T.Ws) (fun w => (slowFactor T.F S0 w)⁻¹)
    (slowCurve ord (slowRestrictR (S0 := S0) χ) T.D T.Ws v)).re

/-- The straightened state of a state value. -/
def straightState (ord : Space k) (χ : Space r) (v : ℝ) : ℝ :=
  v + (stateShift T.F S0 T.D T.Ws (slowCurve ord (slowRestrictR (S0 := S0) χ) T.D T.Ws v)).re

/-- The straightened path law with the constant slope `A / b_L`. -/
theorem straight_path_law (aq βq : Fin r → ℚ) (hβq : ∀ j, (βq j : ℝ) = T.β j)
    (ha0 : ∀ j ∈ S0, aq j = 0) (ord : Space k) (hord : complexify ord ∈ ball T.o0 (T.δ / 2))
    (χ : Space r) (A : ℝ) (W : ℝ → ℝ) {θL θR : ℝ}
    (hv : ∀ θ ∈ Icc θL θR, HasDerivAt W (A * T.F.realValue (Fin.append (Fin.append ord
      (logTrajProfiles aq βq χ θ (W θ))) (fun _ : Fin 1 => (0 : ℝ)))) θ)
    (hFd : ∀ θ ∈ Icc θL θR, complexify (Fin.append (Fin.append ord
      (logTrajProfiles aq βq χ θ (W θ))) (fun _ : Fin 1 => (0 : ℝ))) ∈ T.F.domain)
    (hXs : ∀ θ ∈ Icc θL θR,
      ‖slowRestrict S0 (complexify (logTrajProfiles aq βq χ θ (W θ)))‖ ≤ T.δ / 2)
    (hY : ∀ θ ∈ Icc θL θR, ‖slowRestrict S0 (T.straighten (complexify ord)
      (complexify (logTrajProfiles aq βq χ θ (W θ))))‖ < T.r0) :
    ∀ θ ∈ Icc θL θR, HasDerivAt (fun θ => T.straightState ord χ (W θ))
      ((A / T.bAt ord χ (W θL)) *
        T.field.realValue (Fin.append (Fin.append ord (logTrajProfiles aq βq χ θ
          (T.straightState ord χ (W θ)))) (fun _ : Fin 1 => (0 : ℝ)))) θ := by
  have hδ := T.δ_pos
  have hcurve : ∀ θ, slowCurve ord (slowRestrictR (S0 := S0) χ) T.D T.Ws (W θ) =
      Fin.append (complexify ord) (slowRestrict S0
        (complexify (logTrajProfiles aq βq χ θ (W θ)))) := fun θ =>
    T.slowCurve_eq aq βq hβq ha0 ord χ θ (W θ)
  have hU : ∀ θ ∈ Icc θL θR, slowCurve ord (slowRestrictR (S0 := S0) χ) T.D T.Ws (W θ) ∈
      ball (Fin.append T.o0 (0 : ComplexSpace S0.card)) T.δ := by
    intro θ hθ
    rw [hcurve]
    exact (append_mem_ball_iff _ _ _ _ hδ).mpr ⟨ball_subset_ball (by linarith) hord,
      by rw [mem_ball, dist_zero_right]; linarith [hXs θ hθ]⟩
  have hconst := T.avg_const_on_path ord χ W _ hv hU
  intro θ hθ
  have h := T.path_ode aq βq hβq ha0 ord hord χ A W θ (hv θ hθ) (hFd θ hθ) (hXs θ hθ) (hY θ hθ)
  rw [← hcurve, hconst θ hθ] at h
  exact h

#print axioms avg_const_on_path
#print axioms straight_path_law

end L3Setup

end Hilbert16.TerminalAnnuli
