import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FixedLowerDerivative
import Hilbert16.CleanRoom.LayoutReadingJets
import Hilbert16.CleanRoom.LayoutTangent
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerCoercive
import Hilbert16.CleanRoom.LowerDirections
import Hilbert16.CleanRoom.LowerResponse
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.ThicknessDrop
/-! # The fresh column of the inverse records

The center contribution to this column vanishes, including its
record entries. The correction at fixed lower output costs the
inverse norm and the first derivative of the completed records.
Source: `05-elimination.tex:334–352,912–929`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {M : Layout V e r}
  {i t : ℕ} {x : Space (X.n + e)} {y : Space (Y.n + e)} {δ : ℝ}

theorem fresh_columns (retain : V.retention = R.retention)
    (records : ∀ j, M.records j = R.ambientSlot (L.records j))
    (inside : x ∈ M.domain i) (hd : 0 ≤ δ)
    (near : ∀ v j, |M.tangent i x v (R.ambientSlot j) -
      L.tangent t y (R.dropParameter v) j| ≤ δ * ‖v‖) :
    ‖R.lowerOut (fderiv ℝ (M.square i) x R.unitParameter)‖ ≤ δ ∧
    ‖fderiv ℝ (M.output i) x R.unitParameter‖ ≤ δ := by
  have column (j : Fin (J.n + J.k)) :
      ‖M.tangent i x R.unitParameter (R.ambientSlot j)‖ ≤ δ := by
    have h := near R.unitParameter j
    rw [R.drop_unitParameter, map_zero, Pi.zero_apply, sub_zero] at h
    rw [Real.norm_eq_abs]
    exact h.trans (mul_le_of_le_one_right hd R.norm_unitParameter)
  constructor
  · refine (pi_norm_le_iff_of_nonneg hd).mpr fun j => ?_
    change ‖fderiv ℝ (M.square i) x R.unitParameter
      (Fin.castAdd e (Fin.cast R.center.1.symm j.castSucc))‖ ≤ δ
    have pos : M.squarePosition (Fin.castAdd e (Fin.cast R.center.1.symm j.castSucc)) =
        R.ambientSlot (L.squarePosition (Fin.castAdd e j)) := by
      simp only [Layout.squarePosition, Fin.addCases_left, ambientSlot, retain]
      exact congrArg (Fin.castAdd I.k) (Fin.ext (R.lower_inputs j))
    rw [M.square_tangent inside, pos]
    exact column _
  · refine (pi_norm_le_iff_of_nonneg hd).mpr fun j => ?_
    rw [M.record_tangent inside, records]
    exact column _

def feedbackConstant (A B K : ℝ) : ℝ := max (2 * A) (K + B * (2 * A) * K)

theorem lowerResponse_of_columns {A B K w : ℝ} {a s l : ℕ}
    (hB : 0 < B) (hK : 0 < K) (hw : 0 < w) (one : w ≤ 1) (depth : l + a ≤ s)
    (F : Space (X.n + e) →L[ℝ] Space (X.n + e)) (G : Space (X.n + e) →L[ℝ] Space r)
    (inverse : let H := (R.lowerOut ∘L F) ∘L R.lowerIn
      H.IsInvertible ∧ ‖H.inverse‖ ≤ 2 * A * (w ^ l)⁻¹)
    (bound : ‖G‖ ≤ B)
    (small : ‖R.lowerOut (F R.unitParameter)‖ ≤ K * w ^ s ∧ ‖G R.unitParameter‖ ≤ K * w ^ s) :
    R.lowerResponse F G (feedbackConstant A B K * (w ^ l)⁻¹) (feedbackConstant A B K * w ^ a) := by
  have recs : ‖G ∘L R.lowerIn‖ ≤ B * (w ^ 0)⁻¹ := by
    rw [pow_zero, inv_one, mul_one]
    refine ContinuousLinearMap.opNorm_le_bound _ hB.le fun v => ?_
    exact (G.le_opNorm _).trans (mul_le_mul bound (R.norm_lowerIn v) (norm_nonneg _) hB.le)
  have decrease {j : ℕ} (hj : j ≤ s) : K * w ^ s ≤ K * w ^ j :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hw.le one hj) hK.le
  refine ⟨inverse.1, inverse.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (by positivity)), ?_⟩
  have h := thickness_record_feedback_bound (accuracy := a) hw inverse.2 recs
    (small.1.trans (decrease (by omega))) (small.2.trans (decrease (by omega)))
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

#print axioms fresh_columns
#print axioms lowerResponse_of_columns

end Hilbert16.CleanRoom.LiftRequest
