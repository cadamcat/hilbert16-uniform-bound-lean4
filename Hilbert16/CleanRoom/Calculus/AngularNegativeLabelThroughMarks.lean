import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularPairedAtMarkedRecut
import Hilbert16.CleanRoom.Calculus.AngularPreparedNegativePaired
import Hilbert16.CleanRoom.Calculus.AngularSelectedCutoffReply
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.ExactZeroPrefix
import Hilbert16.CleanRoom.Calculus.ReservedLabelEstimate
import Hilbert16.CleanRoom.Calculus.ReservedPreparedWordValues
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedRootRead
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.Calculus.WindowWorkingLabelValue
import Hilbert16.CleanRoom.Calculus.ZeroLeafLabelValues
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Separation.SuccessorFamilies
/-! # Finite negative-label values through a marked recut

The analytic estimate uses the original value at its lift, with the
seed admitted only at its receding reading cut.
Source: 03-separation.tex:1053–1115,1211–1255,1335–1427;
04-calculus.tex:42–77,504–537,735–817.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus JointGrowth ReserveDraft

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}

/-- The seed at the original angles has the determinations of the
word packet, with a side power allowed by its chart. -/
def NegativeLabelMarkedAdmission (power : ℝ) {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (marks : ι → Bool → Fin m → Tag) : Prop :=
  (∀ i, (A.test i).geometry.sidePower ≤ power) ∧
  ∃ seed : ∀ i, PacketFlagEvaluation C (A.test i), ∀ i, (seed i).lift = marks i

/-- An arbitrary finite first-negative label on the same input is
measured using the chart carriage of its far recut. -/
theorem PreparedWindowWordFrame.exists_negativeLabelValuesAtCutoffs_of_marks
    (P : PreparedWindowWordFrame C growth)
    (cutoffs : ∀ a angles, P.answers.PreciseAtWithCutoffs a angles 0 0)
    (positive : C.tree.array.IsPositive)
    (power : ℝ) (low : 2 < power) (high : power ≤ P.chart.power)
    (sign : Bool) (p : Fin m) (hp : p.val + 1 < m) (α : Space (p.val + 1))
    (reachable : reachableRawPrefix C.tree sign (Nat.succ_le_of_lt p.isLt) α)
    (negative : FirstNegative α) :
    ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (sideFloor : ℝ) (ceil : Fin m → ℝ)
      (lead angle weight decay : ℝ), IsOpen U ∧ complexify b ∈ U ∧ (∀ j, 0 < ceil j) ∧
      0 ≤ lead ∧ 0 < angle ∧ 0 < decay ∧ WindowNegativeLabelValuesFromWhere P.chart.mark U jets sideFloor ceil
        lead angle weight power decay sign p α (C := C) (NegativeLabelMarkedAdmission (C := C) P.chart.power) := by
  obtain ⟨response⟩ := ReserveDraft.PreparedWindowWordFrame.exists_negativeLabelServiceAtCutoffs P cutoffs positive
    power low high sign p hp α reachable negative
  let R := P.answers.admission response.answer
  let ceil j := R.maximumJoinEpsilon j / 4
  obtain ⟨U, jets, sideFloor, cutLead, opened, centre, _, cutLead0, read⟩ :=
    P.exists_fixedPairedLabelValues_atService_of_marks response.answer response.room response.order
      response.oldLead_nonnegative response.serve sign p response.ell (α (Fin.last p.val)) hp
      response.lead response.angle response.weight power response.decay low.le ceil (fun _ => le_rfl)
      (fun S certified tracked _ clock seed => response.selected S certified tracked seed clock)
  rw [response.prefix_eq, child_init_last] at read
  refine ⟨U, jets, sideFloor, ceil, cutLead, response.angle, response.weight, response.decay, opened, centre,
    fun j => div_pos (R.maximumJoinEpsilon_positive j) four_pos, cutLead0, response.angle_positive, response.decay_positive, ?_⟩
  intro W jet taylor side angles fit ι A marks controls within admitted lifts
  obtain ⟨powers, seed, sameMark⟩ := admitted
  exact read W jet taylor side angles fit ι A marks controls within powers seed sameMark lifts

#print axioms PreparedWindowWordFrame.exists_negativeLabelValuesAtCutoffs_of_marks

end Hilbert16.CleanRoom.Cleanup
