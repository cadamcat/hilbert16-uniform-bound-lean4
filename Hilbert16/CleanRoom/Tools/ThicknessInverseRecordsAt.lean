import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LayoutReadingJets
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
import Hilbert16.CleanRoom.Tools.LayoutTangentAt
import Hilbert16.CleanRoom.Tools.RecordsAcrossAdded
/-! # The inverse-record comparison at given free inputs

The projected square and record tangents at the chosen values of the free
inputs satisfy the same linear comparison of inverse columns.
Source: `05-elimination.tex:943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination ContinuousLinearMap

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D E : Endpoint source} {C : Segment Y J D} {L : Layout C e r}
  {R : LiftRequest X I L} {V : Segment X I E} {M : Layout V e r}
  {g : Space X.k} {g' : Space Y.k} {x : Space (X.n + e)} {y : Space (Y.n + e)} {δ ε : ℝ}

/-- The actual input tangent comparison gives the square and record
comparison with the same error on every direction. -/
theorem inverse_record_tangent_comparison_at (retain : V.retention = R.retention)
    (extra : ∀ j, M.exogenous j = R.ambientSlot (L.exogenous j))
    (record : ∀ j, M.records j = R.ambientSlot (L.records j))
    (inside : M.assembleAt g x ∈ E.field.core.realDomain)
    (there : L.assembleAt g' y ∈ D.field.core.realDomain) (hd : 0 ≤ δ) (he : 0 ≤ ε)
    (near : ∀ v j, |M.tangentAt g x v (R.ambientSlot j) -
      L.tangentAt g' y (R.dropParameter v) j| ≤ δ * ‖v‖)
    (invF : (fderiv ℝ (M.squareAt g) x).IsInvertible)
    (invG : (fderiv ℝ (L.squareAt g') y).IsInvertible)
    (lower : ‖L.pointRecords g' y‖ ≤ ε) :
    ‖M.pointRecords g x‖ ≤
      ε + δ * (1 + ‖fderiv ℝ (L.outputAt g') y‖ * ‖(fderiv ℝ (L.squareAt g') y).inverse‖) *
        ‖(fderiv ℝ (M.squareAt g) x).inverse‖ := by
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
  have sq (v : Space (X.n+e)) : ‖fderiv ℝ (L.squareAt g') y (R.dropParameter v) -
      R.dropParameter (fderiv ℝ (M.squareAt g) x v)‖ ≤ δ * ‖v‖ := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hd (norm_nonneg _))).mpr fun j => ?_
    change ‖fderiv ℝ (L.squareAt g') y (R.dropParameter v) j -
      fderiv ℝ (M.squareAt g) x v (R.dropPosition j)‖ ≤ _
    rw [Real.norm_eq_abs,abs_sub_comm,M.squareAt_tangent inside,R.square_position_drop retain extra,L.squareAt_tangent there]
    exact near v (L.squarePosition j)
  have recEq (v : Space (X.n+e)) : ‖fderiv ℝ (M.outputAt g) x v -
      fderiv ℝ (L.outputAt g') y (R.dropParameter v)‖ ≤ δ * ‖v‖ := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hd (norm_nonneg _))).mpr fun j => ?_
    rw [Pi.sub_apply,Real.norm_eq_abs,M.outputAt_tangent inside,L.outputAt_tangent there,record]
    exact near v (L.records j)
  exact inverse_record_comparison _ _ _ _ R.dropParameter ι κ invF invG commute incl hd he sq recEq lower

#print axioms inverse_record_tangent_comparison_at

end Hilbert16.CleanRoom.LiftRequest
