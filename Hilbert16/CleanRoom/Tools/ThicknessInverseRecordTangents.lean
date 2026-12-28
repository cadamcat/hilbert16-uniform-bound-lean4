import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LayoutReadingJets
import Hilbert16.CleanRoom.LayoutTangent
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PackedSecondDerivative
import Hilbert16.CleanRoom.RetainedInputsInverse
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.TangentProjection
import Hilbert16.CleanRoom.ThicknessDrop
import Hilbert16.CleanRoom.Tools.InverseRecordComparison
/-! # The whole retained exogenous block in a thickness lift

The deletion of the fresh thickness parameter identifies the lower
physical and exogenous tangent coordinates. The actual forward
input comparison thus compares the complete lower square and
record maps. Apply the fixed inverse bounds to those same tangent
maps. Source: `05-elimination.tex:943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination ContinuousLinearMap

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D E : Endpoint source} {C : Segment Y J D} {L : Layout C e r}
  {R : LiftRequest X I L} {V : Segment X I E} {M : Layout V e r}
  {i t : ℕ} {x : Space (X.n + e)} {y : Space (Y.n + e)} {δ ε : ℝ}

/-- The actual input tangent comparison gives the square and record
comparison with the same error on every direction. -/
theorem inverse_record_tangent_comparison (retain : V.retention = R.retention)
    (extra : ∀ j, M.exogenous j = R.ambientSlot (L.exogenous j))
    (record : ∀ j, M.records j = R.ambientSlot (L.records j))
    (inside : x ∈ M.domain i) (there : y ∈ L.domain t) (hd : 0 ≤ δ) (he : 0 ≤ ε)
    (near : ∀ v j, |M.tangent i x v (R.ambientSlot j) -
      L.tangent t y (R.dropParameter v) j| ≤ δ * ‖v‖)
    (invF : (fderiv ℝ (M.square i) x).IsInvertible)
    (invG : (fderiv ℝ (L.square t) y).IsInvertible)
    (lower : ‖fderiv ℝ (L.output t) y ∘L ((fderiv ℝ (L.square t) y).inverse ∘L
      ((appendCoordinates Y.n e).toContinuousLinearEquiv.toContinuousLinearMap ∘L inr ℝ (Space Y.n) (Space e)))‖ ≤ ε) :
    ‖fderiv ℝ (M.output i) x ∘L ((fderiv ℝ (M.square i) x).inverse ∘L
      ((appendCoordinates X.n e).toContinuousLinearEquiv.toContinuousLinearMap ∘L inr ℝ (Space X.n) (Space e)))‖ ≤
      ε + δ * (1 + ‖fderiv ℝ (L.output t) y‖ * ‖(fderiv ℝ (L.square t) y).inverse‖) *
        ‖(fderiv ℝ (M.square i) x).inverse‖ := by
  let ι := (appendCoordinates X.n e).toContinuousLinearEquiv.toContinuousLinearMap ∘L inr ℝ (Space X.n) (Space e)
  let κ := (appendCoordinates Y.n e).toContinuousLinearEquiv.toContinuousLinearMap ∘L inr ℝ (Space Y.n) (Space e)
  have iApply (v : Space e) : ι v = Fin.append (0 : Space X.n) v := rfl
  have kApply (v : Space e) : κ v = Fin.append (0 : Space Y.n) v := rfl
  have commute (v : Space e) : R.dropParameter (ι v) = κ v := by
    rw [iApply,kApply]
    funext j
    induction j using Fin.addCases with
    | left j =>
      change Fin.append (0 : Space X.n) v (R.dropPosition (Fin.castAdd e j)) = _
      simp only [dropPosition,Fin.addCases_left,Fin.append_left,Pi.zero_apply]
    | right j =>
      change Fin.append (0 : Space X.n) v (R.dropPosition (Fin.natAdd Y.n j)) = _
      simp only [dropPosition,Fin.addCases_right,Fin.append_right]
  have incl : ‖ι‖ ≤ 1 := appendRight_norm_le X.n e
  have sq (v : Space (X.n+e)) : ‖fderiv ℝ (L.square t) y (R.dropParameter v) -
      R.dropParameter (fderiv ℝ (M.square i) x v)‖ ≤ δ * ‖v‖ := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hd (norm_nonneg _))).mpr fun j => ?_
    change ‖fderiv ℝ (L.square t) y (R.dropParameter v) j -
      fderiv ℝ (M.square i) x v (R.dropPosition j)‖ ≤ _
    rw [Real.norm_eq_abs,abs_sub_comm,M.square_tangent inside,R.square_position_drop retain extra,L.square_tangent there]
    exact near v (L.squarePosition j)
  have recEq (v : Space (X.n+e)) : ‖fderiv ℝ (M.output i) x v -
      fderiv ℝ (L.output t) y (R.dropParameter v)‖ ≤ δ * ‖v‖ := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hd (norm_nonneg _))).mpr fun j => ?_
    rw [Pi.sub_apply,Real.norm_eq_abs,M.record_tangent inside,L.record_tangent there,record]
    exact near v (L.records j)
  exact inverse_record_comparison _ _ _ _ R.dropParameter ι κ invF invG commute incl hd he sq recEq lower

#print axioms inverse_record_tangent_comparison

end Hilbert16.CleanRoom.LiftRequest
