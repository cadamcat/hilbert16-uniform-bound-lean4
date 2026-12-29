import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PositiveDerivChainAt
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingDonorValues
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedRootRead
import Hilbert16.CleanRoom.Calculus.ZeroLeafLabelRoomChoice
import Hilbert16.CleanRoom.Tools.JointLawWindowLiftAtAnswer
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedSuccessor
import Hilbert16.CleanRoom.Calculus.PreparedWindowRebase
import Hilbert16.CleanRoom.Calculus.ZeroLeafPreparedWordTests
/-! # Finite word values on the prepared selected frames -/

noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Filter Set Hilbert16.Blueprint Hilbert16.Separation JointGrowth JointGrowth.ReserveDraft
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- One word packet with its prepared selected answers and the datum on
those same plans and histories. The room and retest controls belong to
the selected chart. Source: `03-separation.tex:91–112,1236–1299`;
`04-calculus.tex:40–77,223–241,356–402,494–537`. -/
structure PreparedWindowWordFrame (core : PacketCore Tag F n b) (growth : PacketRequest m n k b → ℝ) where
  chart : ServedChart core
  near : Set (ComplexSpace n)
  service : RoomService chart near
  regime : PacketRegimeWitness core
  answers : PreparedScalarAnswers chart.carrier core growth
  first : PacketRequest m n k b → answers.Answer
  paid : ∀ R, PaysFiniteRequest R (answers.working (first R))
  joins : ∀ R, (answers.working (first R)).retainedJoins = R.retainedJoins
  within : ∀ R, (answers.working (first R)).ordinary.larger ⊆ near
  below : ∀ a, service.Below (answers.admission a)
  orderTen : ∀ R, 10 ≤ (answers.working (first R)).taylorOrder
  window : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
    (∀ j, Q.maximumJoinEpsilon j ≤ service.ceiling T j) →
    ∃ (depth : RayDepth chart.chart) (jets : ℕ),
      WindowServesRoomsWith chart.chart chart.mark chart.order chart.power near depth jets Q
  backgrounds : WindowBackgroundsIn chart.chart near chart.order
  datum : PacketData core
  planEq : (fun R => (answers.cuts (first R)).plan (paid R)) = datum.plan
  supplyEq : HEq (answers.windowHistoryStates first paid joins service regime within below).availability datum.pathSupply
  rateEq : datum.uniform_forward_anchors.rateConstant = 2
  growthEq : datum.uniform_forward_anchors.growthBound = growth
  certify : ∀ R (B : ControlledHistoryFamily datum R), datum.uniform_forward_anchors.certified R B ↔
    ∃ a : answers.Answer, answers.working a = R ∧ WindowTrackedFamily chart near growth B.family B.evaluation

end Hilbert16.CleanRoom.Cleanup
