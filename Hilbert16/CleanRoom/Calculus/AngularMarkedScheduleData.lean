import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularCappedScalarLater
import Hilbert16.CleanRoom.Calculus.AngularFramedNestedChild
import Hilbert16.CleanRoom.Calculus.AngularLocalMarkedSeeds
import Hilbert16.CleanRoom.Calculus.AngularNativeScheduleData
import Hilbert16.CleanRoom.Calculus.AngularNegativeLabelThroughMarks
import Hilbert16.CleanRoom.Calculus.AngularPreparedNativeWindowDatum
import Hilbert16.CleanRoom.Calculus.AngularScheduledLabelValues
import Hilbert16.CleanRoom.Calculus.AngularScheduledScalarSeed
import Hilbert16.CleanRoom.Calculus.AngularScheduledWindowFit
import Hilbert16.CleanRoom.Calculus.AngularSelectedCutoffReply
import Hilbert16.CleanRoom.Calculus.NestedContours
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ReservedPreparedWordValues
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedRootRead
import Hilbert16.CleanRoom.Calculus.ReservedWindowWorkingSeed
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowWorkingLabelValue
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarSelection
import Hilbert16.CleanRoom.Tools.JointLawWindowLiftReference
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.PrefixSupport
/-! # Native histories for the fitted negative-label schedule

The history data concern one literal finite list calculation in its
selected room. The marked estimate uses those data at the same angles
and working cuts. Source: 03-separation.tex:91–112,142–147,1211–1287;
04-calculus.tex:42–77,504–537,795–817.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus Cleanup

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {K : PacketCore Tag F n b} {V : ServedChart K} {L : Fin v → FrameAtom K}
  {G : Fin v → PacketRequest m n k b → ℝ}
  {C : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}

/-- The record uses the same member histories when the rate bound is
written with an equal constant. -/
private theorem PreparedWindowRecording.castRate {chart : ServedChart C}
    {P : PreparedScalarAnswers chart.carrier C growth} {a : P.Answer}
    {near : Set (ComplexSpace n)} {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {availability : PacketAvailability C plan} {r s : ℝ} (eq : s = r)
    {record : SelectedHistoryFamily availability r (P.working a) → Prop}
    (registered : PreparedWindowRecording P near a record) :
    PreparedWindowRecording P near a
      (fun S : SelectedHistoryFamily availability s (P.working a) => record (S.castRate eq)) := by
  cases eq
  exact registered

/-- Record each measured family in the selected datum. The same
registration serves the marked samples and the reached continuation. -/
theorem FittedScheduleHistoryStore.of_windowRecordings
    (V : ServedChart C) (near : Set (ComplexSpace n)) (D : PacketData C)
    (P : PreparedScalarAnswers V.carrier C growth) (seed : P.Answer)
    {ell : Space m} {p : Fin m} {a : ℝ} (schedule : PreparedNegativeLabelSchedule P seed ell p a)
    (regime : PacketRegimeWitness C) (room : RealNeighbourhood V.chart near)
    (roomWithin : (P.admission seed).ordinary.larger ⊆ near) (ten : 10 ≤ (P.admission seed).taylorOrder)
    (backgrounds : WindowBackgroundsIn V.chart near V.order)
    {depth : RayDepth V.chart} {jets : ℕ}
    (windows : ∀ h ∈ schedule.answers,
      WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets (P.admission h))
    (tails : TrackedCertificatesOnTails V near D growth) (rate : D.uniform_forward_anchors.rateConstant = 2)
    (register : ∀ h ∈ schedule.answers, PreparedWindowRecording P near h
      (D.uniform_forward_anchors.certified (P.working h))) :
    FittedScheduleHistoryStore V near P seed schedule depth jets := by
  let R := P.admission seed
  obtain ⟨lead, lead0, service⟩ := windows seed schedule.seed_mem
  obtain ⟨side, serves⟩ := service R (PacketRequest.SameBeforeCeiling.refl _) (fun _ => le_rfl)
  let seedRecord := D.uniform_forward_anchors.certified (P.working seed)
  obtain ⟨need, lag, points⟩ := cofinalWindowSeedsWithControls_withRecording P seed regime serves
    lead0 backgrounds roomWithin room ten (fun T => seedRecord (T.castRate rate.symm))
    (PreparedWindowRecording.castRate rate.symm (register seed schedule.seed_mem))
  refine ⟨D, tails, ?_, side, lead, need, lag, lead0, serves, ?_⟩
  · intro h present word
    exact recordedCutoffContinuation_of_recording V near D P h word room regime backgrounds
      (windows h present) (register h present)
  · intro W ι A carried s s0 reference fit weight angles jet taylor buffer explicit marks lifts
    exact CofinalWindowSeedsWithControls.ofRateEq rate
      (points reference fit weight angles jet taylor buffer explicit marks lifts)

#print axioms FittedScheduleHistoryStore.of_windowRecordings

set_option maxHeartbeats 6500000 in
/-- The native store is needed only on one selected calculation for
this label. Its cofinal seed and its measured continuations are read at
the recorded contours. -/
theorem PreparedListAnswers.exists_negativeLabelValues_of_certifiedSchedule
    (S : PreparedListAnswers V L G)
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q) (e : Fin v)
    (chart : ServedChart (L e).core) (room : chart.carrier.room = V.carrier.room)
    (background : chart.carrier.background = V.carrier.background)
    (samePower : chart.carrier.sidePower = V.carrier.sidePower)
    (regime : PacketRegimeWitness (L e).core) (positive : (L e).core.tree.array.IsPositive)
    (sign : Bool) (p : Fin m) (hp : p.val + 1 < m) (α : Space (p.val + 1))
    (scheduled : S.CertifiedNegativeLabelSchedule shape e chart room background samePower p α)
    (power : ℝ) (low : 2 < power) (high : power ≤ chart.power) :
    ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (sideFloor : ℝ) (ceil : Fin m → ℝ)
      (lead angle weight decay : ℝ), IsOpen U ∧ Blueprint.complexify b ∈ U ∧ (∀ j, 0 < ceil j) ∧
      0 ≤ lead ∧ 0 < angle ∧ 0 < decay ∧ WindowNegativeLabelValuesFromWhere chart.mark U jets sideFloor ceil
        lead angle weight power decay sign p α (C := (L e).core) (NegativeLabelMarkedAdmission (C := (L e).core) chart.power) := by
  obtain ⟨ν, neg, prefixEq, earlier, near, cap, cap0, seed, schedule, depth, jets, neighbourhood, roomWithin,
    bounds, joins, D, tails, recorded, side, lead, need, lag, lead0, servedSeed, points⟩ := scheduled
  let original := S.scalar (X := V.carrier) shape rfl e
  let scalar := original.withCarrier chart.carrier room background samePower
  have cutoffs (a : scalar.Answer) (ε : Fin m → ℝ) : scalar.PreciseAtWithCutoffs a ε 0 0 :=
    original.withCarrier_cutoffs chart.carrier room background samePower (S.scalar_cutoffs shape e a ε)
  let P := scalar.withAngularCap (shape e) cutoffs cap cap0
  exact exists_negativeLabelValues_of_recordedSchedule chart near D P tails regime
    (scalar.withAngularCap_cutoffs (shape e) cutoffs cap cap0) seed ν positive neg joins sign p hp α prefixEq earlier schedule
    recorded neighbourhood roomWithin (pointOrder := need) (Dfix := lag) lead0 servedSeed bounds (@points) power low high

#print axioms PreparedListAnswers.exists_negativeLabelValues_of_certifiedSchedule

/-- A fixed window service registers the whole schedule in the same
native datum, including its initial cofinal samples. -/
theorem PreparedWindowWordFrame.fittedScheduleHistoryStore (P : PreparedWindowWordFrame C growth)
    (seed : P.answers.Answer) {ell : Space m} {p : Fin m} {a : ℝ}
    (schedule : PreparedNegativeLabelSchedule P.answers seed ell p a)
    {depth : RayDepth P.chart.chart} {jets : ℕ}
    (service : WindowServesRoomsWith P.chart.chart P.chart.mark P.chart.order P.chart.power P.near
      depth jets (P.answers.admission seed))
    (roomWithin : (P.answers.admission seed).ordinary.larger ⊆ P.near)
    (ten : 10 ≤ (P.answers.admission seed).taylorOrder) :
    FittedScheduleHistoryStore P.chart P.near P.answers seed schedule depth jets := by
  let R := P.answers.admission seed
  obtain ⟨lead, lead0, atClass⟩ := service
  obtain ⟨side, serves⟩ := atClass R (PacketRequest.SameBeforeCeiling.refl _) (fun _ => le_rfl)
  obtain ⟨need, lag, points⟩ := cofinalWindowSeedsWithControls_of_preparedRealPool
    P.answers P.first P.paid P.joins P.service P.regime P.within P.below seed serves lead0
    P.backgrounds roomWithin P.service.neighbourhood ten P.planEq P.supplyEq P.rateEq
  refine ⟨P.datum, PreparedWindowWordFrame.trackedCertificatesOnTails P,
    fun h _ word => PreparedWindowWordFrame.recordedCutoffContinuation P h word, side, lead, need, lag, lead0, serves, ?_⟩
  intro W ι A carried s s0 reference fit weight angles jet taylor buffer explicit marks lifts
  exact (points reference fit weight angles jet taylor buffer explicit marks lifts).withRecord
    (fun S tracked => (P.certify _ _).mpr ⟨seed, rfl, tracked⟩)

set_option maxHeartbeats 6500000 in
/-- Fit the finite negative-label schedule to one chart window and attach
the native histories of the selected answers. -/
theorem PreparedListAnswers.certifiedNegativeLabelSchedule_of_fittedNativeHistories
    (S : PreparedListAnswers V L G)
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q) (e : Fin v)
    (chart : ServedChart (L e).core) (room : chart.carrier.room = V.carrier.room)
    (background : chart.carrier.background = V.carrier.background)
    (samePower : chart.carrier.sidePower = V.carrier.sidePower)
    (sign : Bool) (p : Fin m) (hp : p.val + 1 < m) (α : Space (p.val + 1))
    (reachable : reachableRawPrefix (L e).core.tree sign (Nat.succ_le_of_lt p.isLt) α)
    (negative : FirstNegative α) {depth : RayDepth chart.chart}
    (backgrounds : ∃ U : Set (ComplexSpace n), RealNeighbourhood chart.chart U ∧ WindowBackgroundsIn chart.chart U chart.order)
    (windows : ∀ bound : ℕ, ∃ (U : Set (ComplexSpace n)) (ceiling : Fin m → ℝ) (jets : ℕ),
      RealNeighbourhood chart.chart U ∧ (∀ j, 0 < ceiling j) ∧
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
        (∀ j, Q.maximumJoinEpsilon j ≤ ceiling j) →
        WindowServesRoomsWith chart.chart chart.mark chart.order chart.power U depth jets Q)
    (native : S.FittedNativeHistoryStores shape e chart room background samePower depth) :
    S.CertifiedNegativeLabelSchedule shape e chart room background samePower p α := by
  obtain ⟨ν, neg, prefixEq, earlier, U, O, jets, cap, cap0, seed, schedule, neighbourhood,
    within, bounds, joins, order, serves⟩ :=
    S.exists_fittedNegativeLabelSchedule shape e chart room background samePower sign p hp α reachable negative backgrounds windows
  let original := S.scalar (X := V.carrier) shape rfl e
  let scalar := original.withCarrier chart.carrier room background samePower
  have cutoffs (a : scalar.Answer) (ε : Fin m → ℝ) : scalar.PreciseAtWithCutoffs a ε 0 0 :=
    original.withCarrier_cutoffs chart.carrier room background samePower (S.scalar_cutoffs shape e a ε)
  let P := scalar.withAngularCap (shape e) cutoffs cap cap0
  have store := native U O jets cap cap0 seed (exponentCoordinates m ν) p (α (Fin.last p.val)) schedule
    neighbourhood within joins order serves
  have roomWithin : (P.admission seed).ordinary.larger ⊆ U := by
    change (P.working seed).ordinary.larger ⊆ U
    rw [(serves seed schedule.seed_mem).1]
    exact within
  exact ⟨ν, neg, prefixEq, earlier, U, cap, cap0, seed, schedule, depth, jets, neighbourhood, roomWithin,
    bounds, joins, store⟩

#print axioms PreparedListAnswers.certifiedNegativeLabelSchedule_of_fittedNativeHistories

set_option maxHeartbeats 6500000 in
/-- The order-indexed windows and native histories of the selected
occurrence give its matched negative-label estimates. -/
theorem PreparedListAnswers.exists_negativeLabelValues_of_fittedNativeHistories
    (S : PreparedListAnswers V L G)
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q) (e : Fin v)
    (chart : ServedChart (L e).core) (room : chart.carrier.room = V.carrier.room)
    (background : chart.carrier.background = V.carrier.background)
    (samePower : chart.carrier.sidePower = V.carrier.sidePower)
    (regime : PacketRegimeWitness (L e).core) (positive : (L e).core.tree.array.IsPositive)
    (sign : Bool) (p : Fin m) (hp : p.val + 1 < m) (α : Space (p.val + 1))
    (reachable : reachableRawPrefix (L e).core.tree sign (Nat.succ_le_of_lt p.isLt) α)
    (negative : FirstNegative α) {depth : RayDepth chart.chart}
    (backgrounds : ∃ U : Set (ComplexSpace n), RealNeighbourhood chart.chart U ∧ WindowBackgroundsIn chart.chart U chart.order)
    (windows : ∀ bound : ℕ, ∃ (U : Set (ComplexSpace n)) (ceiling : Fin m → ℝ) (jets : ℕ),
      RealNeighbourhood chart.chart U ∧ (∀ j, 0 < ceiling j) ∧
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
        (∀ j, Q.maximumJoinEpsilon j ≤ ceiling j) →
        WindowServesRoomsWith chart.chart chart.mark chart.order chart.power U depth jets Q)
    (native : S.FittedNativeHistoryStores shape e chart room background samePower depth)
    (power : ℝ) (low : 2 < power) (high : power ≤ chart.power) :
    ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (sideFloor : ℝ) (ceil : Fin m → ℝ)
      (lead angle weight decay : ℝ), IsOpen U ∧ Blueprint.complexify b ∈ U ∧ (∀ j, 0 < ceil j) ∧
      0 ≤ lead ∧ 0 < angle ∧ 0 < decay ∧ WindowNegativeLabelValuesFromWhere chart.mark U jets sideFloor ceil
        lead angle weight power decay sign p α (C := (L e).core) (NegativeLabelMarkedAdmission (C := (L e).core) chart.power) := by
  exact S.exists_negativeLabelValues_of_certifiedSchedule shape e chart room background samePower regime positive
    sign p hp α (S.certifiedNegativeLabelSchedule_of_fittedNativeHistories shape e chart room background samePower
      sign p hp α reachable negative backgrounds windows native) power low high

#print axioms PreparedListAnswers.exists_negativeLabelValues_of_fittedNativeHistories
#print axioms PreparedWindowWordFrame.fittedScheduleHistoryStore

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
