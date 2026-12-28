import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularPreparedNegativeLabel
import Hilbert16.CleanRoom.Calculus.AngularSelectedCutoffReply
import Hilbert16.CleanRoom.Calculus.AngularSelectedNegativeLabel
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ReservedPreparedWordValues
import Hilbert16.CleanRoom.Calculus.ReservedWindowFixedPairedLabels
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedRootRead
import Hilbert16.CleanRoom.Calculus.ReservedWindowRootFits
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowWorkingLabelValue
import Hilbert16.CleanRoom.Calculus.ZeroLeafLabelValues
import Hilbert16.CleanRoom.Calculus.ZeroLeafRootRooms
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingLabelData
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.SuccessorFamilies
/-! # The finite negative-label estimate on paired marked inputs

The selected answer's strip service fixes its contact with the seed.
The finite separation of each first-negative raw then gives the
constant-angle value bound at the same complex input and mark.
Source: 03-separation.tex:91–112,1236–1287,1335–1427;
04-calculus.tex:42–77,504–534,795–817.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}

/-- The selected finite donor and the admitting service are fixed before
taking the sequence of marked inputs. -/
structure PreparedNegativeLabelService (P : PreparedWindowWordFrame C growth)
    (p : Fin m) (hp : p.val + 1 < m) (α : Space (p.val + 1)) (power : ℝ) where
  answer : P.answers.Answer
  ell : Space m
  prefix_eq : prefixCoefficients ell p = Fin.init α
  room : (P.answers.admission answer).ordinary.larger ⊆ P.near
  order : 10 ≤ (P.answers.admission answer).taylorOrder
  depth : RayDepth P.chart.chart
  jets : ℕ
  oldLead : ℝ
  oldLead_nonnegative : 0 ≤ oldLead
  side : ℝ
  serve : WindowServesRoomsAt P.chart.chart P.chart.mark P.chart.order P.chart.power P.near
    depth jets (P.answers.admission answer) side oldLead
  lead : ℝ
  angle : ℝ
  weight : ℝ
  decay : ℝ
  angle_positive : 0 < angle
  decay_positive : 0 < decay
  selected : ∀ S : ControlledHistoryFamily P.datum (P.answers.working answer),
    P.datum.uniform_forward_anchors.certified (P.answers.working answer) S →
    WindowTrackedFamily P.chart P.near growth S.family S.evaluation →
    PreparedWindowSeedControls P.chart P.near S.family side → ClockValuesAtMost S.family.threshold 0 →
    Nonempty (WorkingLabelRead S p ell (α (Fin.last p.val)) hp lead angle weight power decay)

set_option maxHeartbeats 6500000 in
/-- Prepare the service and the actual donor of one first-negative label. -/
theorem PreparedWindowWordFrame.exists_negativeLabelServiceAtCutoffs
    (P : PreparedWindowWordFrame C growth)
    (cutoffs : ∀ a angles, P.answers.PreciseAtWithCutoffs a angles 0 0)
    (positive : C.tree.array.IsPositive)
    (power : ℝ) (low : 2 < power) (high : power ≤ P.chart.power)
    (sign : Bool) (p : Fin m) (hp : p.val + 1 < m) (α : Space (p.val + 1))
    (reachable : reachableRawPrefix C.tree sign (Nat.succ_le_of_lt p.isLt) α)
    (negative : FirstNegative α) :
    Nonempty (PreparedNegativeLabelService P p hp α power) := by
  obtain ⟨ν, neg, prefixEq, hlt⟩ := exists_exponent_of_firstNegative_label (p := p) negative
  have reached : reachableRawPrefix C.tree sign (Nat.succ_le_of_lt p.isLt)
      (Fin.snoc (Fin.init α) (α (Fin.last p.val))) := by
    rw [Fin.snoc_init_self]
    exact reachable
  have child := ((reachableRawPrefix_snoc_iff C.tree sign p (Fin.init α) (α (Fin.last p.val)) _).mp reached).2
  have earlier : α (Fin.last p.val) ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p) := by
    refine ⟨?_, hlt⟩
    rw [prefixEq]
    cases hs : sign
    · exact Or.inr (by simpa only [hs] using child)
    · exact Or.inl (by simpa only [hs] using child)
  obtain ⟨r, hr, fits⟩ := exists_chainRootFits_room C ν
  let O := concentricRoom b (ρ := r / 4) (by linarith)
  let request : PacketRequest m n k b := PacketRequest.empty O
  have hit : closure request.ordinary.larger ⊆ Metric.closedBall (complexify b) r := by
    refine (closure_mono ?_).trans Metric.closure_ball_subset_closedBall
    change Metric.ball (complexify b) (2 * (r / 4)) ⊆ Metric.ball (complexify b) r
    exact Metric.ball_subset_ball (by linarith)
  let a := P.first request
  let W := P.answers.working a
  let R := P.answers.admission a
  have fit : ChainRootFitsAt C W ν := fits W
    ((closure_mono (P.paid request).refines.exceptAngles.larger).trans hit)
  have joins : W.retainedJoins = ∅ := P.joins request
  obtain ⟨T, jet, taylor, capped⟩ := P.below a
  obtain ⟨depth, serviceJets, oldLead, nonneg, atClass⟩ := P.window T R jet taylor capped
  obtain ⟨serviceSide, served⟩ := atClass R (PacketRequest.SameBeforeCeiling.refl _) (fun _ => le_rfl)
  obtain ⟨lead, angle, weight, decay, _, angle0, decay0, selected⟩ :=
    PreparedWindowWordFrame.exists_workingNegativeLabelAtCutoffs P cutoffs a ν fit positive neg joins
      R.maximumJoinEpsilon R.maximumJoinEpsilon_positive serviceSide power low high p hp (α (Fin.last p.val)) earlier
  exact ⟨⟨a, exponentCoordinates m ν, prefixEq, P.within request, P.orderTen request,
    depth, serviceJets, oldLead, nonneg, serviceSide, served, lead, angle, weight, decay, angle0, decay0, selected⟩⟩

set_option maxHeartbeats 6500000 in
/-- The selected prepared answer gives a fixed positive rate at any
finite first-negative label, including an earlier negative ancestor's
later descendant. -/
theorem PreparedWindowWordFrame.exists_negativeLabelValuesAtCutoffs
    (P : PreparedWindowWordFrame C growth)
    (cutoffs : ∀ a angles, P.answers.PreciseAtWithCutoffs a angles 0 0)
    (positive : C.tree.array.IsPositive)
    (power : ℝ) (low : 2 < power) (high : power ≤ P.chart.power)
    (sign : Bool) (p : Fin m) (hp : p.val + 1 < m) (α : Space (p.val + 1))
    (reachable : reachableRawPrefix C.tree sign (Nat.succ_le_of_lt p.isLt) α)
    (negative : FirstNegative α) :
    ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (sideFloor : ℝ) (ceil : Fin m → ℝ)
      (lead angle weight decay : ℝ), IsOpen U ∧ complexify b ∈ U ∧ (∀ j, 0 < ceil j) ∧
      0 ≤ lead ∧ 0 < angle ∧ 0 < decay ∧ weight ≤ sideFloor ∧
      WindowNegativeLabelValuesFrom P.chart.mark U jets sideFloor ceil lead angle weight power decay
        sign p α P.chart.carrier := by
  obtain ⟨response⟩ := PreparedWindowWordFrame.exists_negativeLabelServiceAtCutoffs P cutoffs positive
    power low high sign p hp α reachable negative
  let R := P.answers.admission response.answer
  let ceil j := R.maximumJoinEpsilon j / 4
  obtain ⟨U, jets, sideFloor, cutLead, opened, centre, sideLe, cutLead0, read⟩ :=
    P.exists_fixedPairedLabelValues_atService response.answer response.room response.order response.oldLead_nonnegative response.serve
      sign p response.ell (α (Fin.last p.val)) hp response.lead response.angle response.weight power response.decay low.le ceil
      (fun _ => le_rfl) (fun S certified tracked _ clock seed => response.selected S certified tracked seed clock)
  refine ⟨U, jets, sideFloor, ceil, cutLead, response.angle, response.weight, response.decay, opened, centre,
    fun j => div_pos (R.maximumJoinEpsilon_positive j) four_pos, cutLead0, response.angle_positive, response.decay_positive, sideLe, ?_⟩
  rw [response.prefix_eq, child_init_last] at read
  exact read

#print axioms PreparedWindowWordFrame.exists_negativeLabelServiceAtCutoffs
#print axioms PreparedWindowWordFrame.exists_negativeLabelValuesAtCutoffs

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
