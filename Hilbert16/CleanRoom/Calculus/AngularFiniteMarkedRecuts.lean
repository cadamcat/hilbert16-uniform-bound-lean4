import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularFiniteFittedReduction
import Hilbert16.CleanRoom.Calculus.AngularFiniteNativeService
import Hilbert16.CleanRoom.Calculus.AngularFinitePreparedFrames
import Hilbert16.CleanRoom.Calculus.AngularMarkedCarriage
import Hilbert16.CleanRoom.Calculus.AngularNegativeLabelThroughMarks
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCoreMark
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PreparedNegativePrefixValues
import Hilbert16.CleanRoom.Calculus.ReservedPreparedWordValues
import Hilbert16.CleanRoom.Calculus.RetainedDerivativeChain
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.RetainedWordFrame
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowWorkingLabelValue
import Hilbert16.CleanRoom.Calculus.ZeroLeafLabelRoomChoice
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The finite-word negative rate through the marked recuts

Only the side powers of the original seeds have to fit the chart.
The real backgrounds and the ordinary Taylor data are read at the
restarted cuts of the actual marked points.
Source: 03-separation.tex:91–112,1236–1297,1335–1427;
04-calculus.tex:42–77,407–432,494–537,735–817.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart K} {D : PacketData C}
  {S : RoomComplexPathSupply C D} {near : Set (ComplexSpace n)}

/-- The selected response starts from a family below the marked chart's
allowed side power. Source: 02-flags.tex:597–617; 04-calculus.tex:46–52. -/
def PreparedMarkedSeedPower (V : ServedChart K) (D : PacketData C)
    (S : RoomComplexPathSupply C D) : Prop :=
  ∀ {room words} (c : CoreConfiguration D S room words),
    c.Marked V.mark → TerminalStripMode.familyWithin .bounded c.A → ResponseSourceLosses c.O →
    ∀ i, (c.A.test i).geometry.sidePower ≤ V.power

theorem PreparedMarkedSeedPower.of_carrier (fit : D.carrier.sidePower ≤ V.power) :
    PreparedMarkedSeedPower V D S :=
  fun c _ _ _ i => (c.carried.side_power i).trans fit

/-- Carriage back to the marked chart gives the side bound on the
same family that enters the configured packet reply. -/
theorem PreparedMarkedSeedPower.of_carriage
    (carried : ∀ {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι},
      D.carrier.Carries A → V.carrier.Carries A) :
    PreparedMarkedSeedPower V D S :=
  fun c _ _ _ i => (carried c.carried).side_power i

#print axioms PreparedMarkedSeedPower.of_carriage

set_option maxHeartbeats 6500000 in
/-- The selected finite word frames and the side-power bound give the
negative-prefix estimate on the admitted response. The original seed
is recut through the same mark before using the bounded windows. -/
theorem PreparedListedDatumOn.finiteAdmittedLabelReads_of_marked_recuts (hm : 0 < m)
    (listed : PreparedListedDatumOn V D) (service : RoomService V near)
    (window : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
      (∀ j, Q.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ),
        WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (side : PreparedMarkedSeedPower V D S) :
    PreparedFiniteAdmittedLabelReads V hm D S := by
  classical
  intro positive N
  let Dc := retainedChain hm C D positive
  let Words := {w : List (ComplexDerivativeSlot (n + k)) // w.length ≤ N}
  let frame (w : Words) : FittedNegativeWordFrame (Dc.packet w.val) V :=
    Classical.choice (listed.exists_cutoffWordFrames_of_service hm service window backgrounds w.val)
  let power := min V.power 4
  have power0 : 2 < power := lt_min V.room (by norm_num)
  refine ⟨near, power, fun w {_ _} A marks => NegativeLabelMarkedAdmission (C := Dc.packet w.val)
      (frame w).frame.chart.power A marks, service.neighbourhood.opened, service.neighbourhood.contains,
    min_le_right _ _, ?_, ?_⟩
  · intro room words c _ marked bounded losses
    have powers := side c marked bounded losses
    refine ⟨fun w => ?_, fun i => le_min (powers i) (c.A.test i).geometry.sidePower_upper⟩
    let restriction := retainedWordRestriction hm C D w.val
    let seed (i : c.ι) := PacketFlagEvaluation.onSameDetermination restriction.background.symm
      restriction.logarithm.symm (c.seed i)
    exact ⟨fun i => (powers i).trans_eq (frame w).power.symm, seed, fun _ => rfl⟩
  · intro w label
    let P := frame w
    have powerFit : power ≤ P.frame.chart.power := (min_le_left _ _).trans_eq P.power.symm
    obtain ⟨U, jets, sideFloor, ceil, lead, angle, weight, decay, openU, memU, ceil0, lead0, angle0, decay0, read⟩ :=
      PreparedWindowWordFrame.exists_negativeLabelValuesAtCutoffs_of_marks P.frame P.cutoffs (Dc.positive w.val)
        power power0 powerFit label.sign label.band label.nonterminal label.coefficients label.reachable label.negative
    rw [P.mark] at read
    exact ⟨U, jets, sideFloor, ceil, lead, angle, weight, decay, openU, memU, ceil0, lead0, angle0, decay0, read⟩

/-- The finite marked donor reads give the negative-prefix estimate
at the prescribed cutoff floor. -/
theorem PreparedListedDatumOn.negativeRateBelowLastAfter_of_marked_recuts (hm : 0 < m)
    (listed : PreparedListedDatumOn V D) (service : RoomService V near)
    (window : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
      (∀ j, Q.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ),
        WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (side : PreparedMarkedSeedPower V D S) :
    NegativeRateBelowLastAfterWithSourceLosses D S V.mark :=
  negativeRateBelowLastAfter_of_admitted_label_reads hm
    (listed.finiteAdmittedLabelReads_of_marked_recuts hm service window backgrounds side)

/-- The selected finite-label estimate suffices on every marked input
of the negative-prefix value law. -/
theorem preparedNegativePrefixValues_of_finiteAdmittedLabelReads
    (prepare : ∀ {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
      {C K : PacketCore Tag F n b} (V : ServedChart K) (D : PacketData C)
      (S : RoomComplexPathSupply C D) (hm : 0 < m),
      PreparedMarkedRead V D S → PreparedFiniteAdmittedLabelReads V hm D S) :
    PreparedNegativePrefixValues := by
  intro Tag m n k F b C K V D S hm marked
  exact negativeRateBelowLastAfter_of_admitted_label_reads hm (prepare V D S hm marked)

#print axioms PreparedMarkedSeedPower.of_carrier
#print axioms PreparedListedDatumOn.finiteAdmittedLabelReads_of_marked_recuts
#print axioms PreparedListedDatumOn.negativeRateBelowLastAfter_of_marked_recuts
#print axioms preparedNegativePrefixValues_of_finiteAdmittedLabelReads

end Hilbert16.CleanRoom.Route
