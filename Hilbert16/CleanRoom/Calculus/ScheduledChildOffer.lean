import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.ChartFrameServed
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLiteralReference
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNativeCleanup
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.ScheduledChildCut
import Hilbert16.CleanRoom.Calculus.ScheduledChildLiteral
import Hilbert16.CleanRoom.Calculus.ScheduledChildMatch
import Hilbert16.CleanRoom.Calculus.ScheduledDeletedFringe
import Hilbert16.CleanRoom.Calculus.ScheduledDeletedValue
import Hilbert16.CleanRoom.Calculus.ScheduledGapOrders
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # A selected estimate for one marked child

A single earlier admission covers the entire family of trial
points. Its restriction to the working cut has the prescribed
angles and power. The estimate is then read at each marked input.
Source: `03-separation.tex:115–147,1335–1354`, `04-calculus.tex:494–537,839–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates
open JointGrowth JointGrowth.ReserveDraft.PreparedListAnswerData PositiveAnalytic

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {R W : PacketRequest m n k b}
  {ι κ : Type} {A : ControlledPacketTests F b W ι}
  {seed : ∀ i, PacketFlagEvaluation C (A.test i)} {O : FlagPacketResponse A seed}
  {d : DeletedChild C} {rate lead time : ℝ} {w : List (ComplexDerivativeSlot (n + k))}
  {V : ServedChart K} {prepared : ChildCut m k b} {D : PacketData C}

def DeletedChild.Offer (d : DeletedChild C) (V : ServedChart K) (prepared : ChildCut m k b)
    (w : List (ComplexDerivativeSlot (n + k))) (rate lead : ℝ) : Prop :=
  ∀ {I : Type} (B : ControlledPacketTests F b
      (prepared.working.familyAdmission prepared.reserve prepared.nonnegative) I)
    (L : ControlledPacketTests F b prepared.working I)
    (flags : ∀ i, PacketFlagEvaluation C (L.test i)) {hard : FamilyControls m},
    (∀ i, L.test i = (B.test i).weaken (prepared.working.refines_familyAdmission prepared.nonnegative)) →
    B.InAngularRooms → ChartCarries V.chart V.power B → L.WithinWindowControls hard →
    (∀ i, (flags i).lift = V.mark (L.test i).path.freeLog) → CommonFar L L.threshold →
    (∀ i, (L.test i).geometry.epsilon = prepared.working.maximumJoinEpsilon) →
    ∃ U : FlagPacketResponse L flags, U.family.test = L.test ∧
      ∃ S, GapTransitionsAtBands S ∧ (gapInventory C S).Refines prepared.working ∧ d.JetAt U w rate lead

set_option maxHeartbeats 2300000 in
theorem DeletedChild.Offer.transfer (offer : d.Offer V prepared w rate lead)
    (gaps : GapTransitionsAtBands R) (pay : (gapInventory C R).Refines W)
    (rates : CommonFar A A.threshold) (tests : O.family.test = A.test)
    (marks : ∀ i, (seed i).lift = V.mark (A.test i).path.freeLog)
    (background : C.background = V.chart.background) (logarithm : C.logarithm = V.chart.logarithm)
    {power : ℝ} (carried : CarriedOn D V.chart power)
    {reserve : ℝ} {pos : 0 ≤ reserve} (P : AnalyticLiteralReference A reserve pos)
    {room : Set (ComplexSpace n)} {I : Type} (index : I → ι)
    {ref : ControlledPacketTests F b (W.familyAdmission reserve pos) I}
    {X : WindowFrameTrials V.chart room V.order ref}
    (reading : WindowFrameServing V.chart V.mark V.power prepared.working X)
    {G : RateThreshold m} (common : CommonFar A G)
    (cover : ∀ i, ∀ z ∈ (A.test i).admittedRegion G d.sign d.band .fringe,
      ∃ a : I, index a = i ∧ X.point a = z ∧ X.sign a = d.sign ∧ X.band a = d.band)
    (inputs : ∀ a, X.input a = (A.test (index a)).input (X.point a))
    (refs : ∀ a, ref.test a = P.reference.test (index a))
    (admitted : prepared.Admits D reading.actual) (floor : FloorAfterStarts reading.actual)
    (late : ∀ a, (reading.actual.test a).geometry.commonStart + lead < (X.point a).re) :
    d.JetAt O w rate time := by
  let flags := fun a => Seed.onFrame background logarithm (reading.seed a)
    ((reading.seed a).lift true V.chart.firstBand)
  have oldMark (a : I) : (flags a).lift = V.mark (A.test (index a)).path.freeLog := by
    have same : (ref.test a).path = (A.test (index a)).path := by rw [refs, P.path]
    exact (reading.lifts a).trans (congrArg (fun x : FreePath F => V.mark x.freeLog) same)
  have lower (a : I) (here : X.point a ∈
      ((A.test (index a)).geometry.room (X.sign a) (X.band a)).fringe) :
      ((ref.test a).geometry.room (X.sign a) (X.band a)).good (X.point a).re -
        ((ref.test a).geometry.room (X.sign a) (X.band a)).collarWidth (X.point a).re <
      signedHeight (X.sign a) (X.point a) := by
    rw [refs]
    exact referenceLowerCollar_of_literalRead P.fit (P.literal (index a)) here
  obtain ⟨controls, within⟩ := ControlledPacketTests.exists_windowControls reading.angular
    admitted.2.1.tuned floor reading.buffers reading.taylor
  have newMark (a : I) : (flags a).lift = V.mark (reading.actual.test a).path.freeLog :=
    (reading.lifts a).trans (congrArg V.mark (reading.free_log a)).symm
  obtain ⟨_, ⟨earlier⟩⟩ := admitted.2.2
  let B : ControlledPacketTests F b (prepared.working.familyAdmission prepared.reserve prepared.nonnegative) I :=
    earlier.reference
  have same (a) : reading.actual.test a =
      (B.test a).weaken (prepared.working.refines_familyAdmission prepared.nonnegative) := earlier.reads a
  have held : ChartCarries V.chart power B := by
    obtain ⟨real, bg, high⟩ := carried
    unfold ChartCarries
    rw [← real, ← bg, ← high]
    exact earlier.admitted.2
  have short : ChartCarries V.chart V.power B :=
    ⟨held.tuned, fun a => by have h := reading.side_power a; rw [same] at h; exact h.le,
      held.references, held.taylor⟩
  obtain ⟨U, kept, _, more, paid, jet⟩ := offer B reading.actual flags same earlier.admitted.1 short
    within newMark reading.threshold_rateGap reading.joins
  exact JetAt.ofServing gaps pay rates tests marks reading index U kept oldMark more paid jet common cover
    inputs lower late (fun a => by rw [refs, P.path])

#print axioms DeletedChild.Offer.transfer

end Hilbert16.CleanRoom.Route
