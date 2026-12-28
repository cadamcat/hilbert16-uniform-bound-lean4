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
import Hilbert16.CleanRoom.Calculus.AngularFramedNestedChild
import Hilbert16.CleanRoom.Calculus.AngularLocalMarkedSeeds
import Hilbert16.CleanRoom.Calculus.AngularNegativeLabelThroughMarks
import Hilbert16.CleanRoom.Calculus.AngularPairedAtMarkedRecut
import Hilbert16.CleanRoom.Calculus.AngularPreparedNegativeLabel
import Hilbert16.CleanRoom.Calculus.AngularScheduledWindowFit
import Hilbert16.CleanRoom.Calculus.AngularSelectedCutoffReply
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ReservedLabelEstimate
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedRootRead
import Hilbert16.CleanRoom.Calculus.ReservedWindowWorkingSeed
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowWorkingLabelValue
import Hilbert16.CleanRoom.Calculus.ZeroLeafLabelValues
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingLabelData
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWindowLiftReference
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.SuccessorFamilies
/-! # Negative-label values on a scheduled bounded window

The finite schedule supplies the cut of each reply at its own contour.
The marked sampler pairs the resulting bound with the point in the
original response. Source: 03-separation.tex:91–112,1236–1287,1335–1427;
04-calculus.tex:42–77,504–537,795–817.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.Separation Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}

set_option maxHeartbeats 6500000 in
/-- Read the scheduled negative label on the same complex inputs and
marks as the original response. -/
theorem exists_negativeLabelValues_of_recordedSchedule
    (V : ServedChart C) (near : Set (ComplexSpace n)) (D : PacketData C)
    (P : PreparedScalarAnswers V.carrier C growth)
    (tails : TrackedCertificatesOnTails V near D growth) (regime : PacketRegimeWitness C)
    (cutoffs : ∀ a angles, P.PreciseAtWithCutoffs a angles 0 0)
    (seed : P.Answer) (ν : Retest.FlagExponent m)
    (positive : C.tree.array.IsPositive)
    (negative : ∃ j : Fin m, (∀ i < j, exponentCoordinates m ν i = 0) ∧ exponentCoordinates m ν j < 0)
    (joinless : (P.working seed).retainedJoins = ∅)
    (sign : Bool) (p : Fin m) (hp : p.val + 1 < m) (α : Space (p.val + 1))
    (prefix_eq : prefixCoefficients (exponentCoordinates m ν) p = Fin.init α)
    (earlier : α (Fin.last p.val) ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p))
    (schedule : PreparedNegativeLabelSchedule P seed (exponentCoordinates m ν) p (α (Fin.last p.val)))
    (recorded : ∀ answer ∈ schedule.answers, [] ∈ (P.working answer).derivatives → RecordedCutoffContinuation V near D P answer)
    (neighbourhood : RealNeighbourhood V.chart near)
    (roomWithin : (P.admission seed).ordinary.larger ⊆ near)
    {depth : RayDepth V.chart} {serviceJets pointOrder : ℕ} {side oldLead Dfix : ℝ}
    (nonneg : 0 ≤ oldLead)
    (served : WindowServesRoomsAt V.chart V.mark V.order V.power near depth serviceJets (P.admission seed) side oldLead)
    (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (points : ∀ {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
        {carried : V.Carries A} {s : ℝ} {s0 : 0 < s}, WindowLiftReference depth A carried s0 →
      W.ordinary.larger ⊆ (P.admission seed).ordinary.smaller → side ≤ W.minimumSideWeight →
      (∀ j, 4 * W.maximumJoinEpsilon j ≤ (P.admission seed).maximumJoinEpsilon j) →
      pointOrder ≤ W.jetOrder → pointOrder ≤ W.taylorOrder → (∀ i, (A.test i).geometry.bufferPower ≤ 8) →
      (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - W.backstep)) →
      ∀ marks : ι → Bool → Fin m → Tag, (∀ i, marks i = V.mark (A.test i).path.freeLog) →
      CofinalWindowSeedsWithControls D.pathSupply D.uniform_forward_anchors.rateConstant V near growth
        A marks (P.working seed) (s + Dfix) side (D.uniform_forward_anchors.certified (P.working seed)))
    (power : ℝ) (low : 2 < power) (high : power ≤ V.power) :
    ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (sideFloor : ℝ) (ceil : Fin m → ℝ)
      (lead angle weight decay : ℝ), IsOpen U ∧ complexify b ∈ U ∧ (∀ j, 0 < ceil j) ∧
      0 ≤ lead ∧ 0 < angle ∧ 0 < decay ∧ WindowNegativeLabelValuesFromWhere V.mark U jets sideFloor ceil
        lead angle weight power decay sign p α (C := C) (NegativeLabelMarkedAdmission (C := C) V.power) := by
  let R := P.admission seed
  let ceil j := R.maximumJoinEpsilon j / 4
  let ell := exponentCoordinates m ν
  obtain ⟨advance, angle, weight, decay, _, angle0, decay0, selected⟩ :=
    exists_workingNegativeLabel_of_recordedSchedule V near D P tails regime cutoffs seed ν positive negative
      joinless R.maximumJoinEpsilon R.maximumJoinEpsilon_positive side power low high p hp (α (Fin.last p.val))
      earlier schedule recorded
  obtain ⟨U, jets, sideFloor, cutLead, opened, centre, _, cutLead0, read⟩ :=
    exists_fixedPairedLabelValues_of_localSampler V D neighbourhood regime R (P.working seed) roomWithin
      nonneg served backgrounds (@points) sign p ell (α (Fin.last p.val)) hp advance angle weight power decay
      low.le ceil (fun _ => le_rfl) (fun S certified tracked _ clock geo => selected S certified tracked geo clock)
  rw [show prefixCoefficients ell p = Fin.init α from prefix_eq, child_init_last] at read
  refine ⟨U, jets, sideFloor, ceil, cutLead, angle, weight, decay, opened, centre,
    fun j => div_pos (R.maximumJoinEpsilon_positive j) four_pos, cutLead0, angle0, decay0, ?_⟩
  intro W jet taylor side angles fit ι A marks controls within admitted lifts
  obtain ⟨powers, flags, sameMarks⟩ := admitted
  exact read W jet taylor side angles fit ι A marks controls within powers flags sameMarks lifts

set_option maxHeartbeats 6500000 in
/-- When a schedule registers its states in the native datum, its
local windows supply both the cofinal seed and every measured donor. -/
theorem exists_negativeLabelValues_of_fittedWindowStore
    (V : ServedChart C) (near : Set (ComplexSpace n)) (D : PacketData C)
    (P : PreparedScalarAnswers V.carrier C growth)
    (tails : TrackedCertificatesOnTails V near D growth) (regime : PacketRegimeWitness C)
    (cutoffs : ∀ a angles, P.PreciseAtWithCutoffs a angles 0 0)
    (seed : P.Answer) (ν : Retest.FlagExponent m)
    (positive : C.tree.array.IsPositive)
    (negative : ∃ j : Fin m, (∀ i < j, exponentCoordinates m ν i = 0) ∧ exponentCoordinates m ν j < 0)
    (joinless : (P.working seed).retainedJoins = ∅)
    (sign : Bool) (p : Fin m) (hp : p.val + 1 < m) (α : Space (p.val + 1))
    (prefix_eq : prefixCoefficients (exponentCoordinates m ν) p = Fin.init α)
    (earlier : α (Fin.last p.val) ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p))
    (schedule : PreparedNegativeLabelSchedule P seed (exponentCoordinates m ν) p (α (Fin.last p.val)))
    (neighbourhood : RealNeighbourhood V.chart near) (roomWithin : (P.admission seed).ordinary.larger ⊆ near)
    (ten : 10 ≤ (P.admission seed).taylorOrder)
    {depth : RayDepth V.chart} {serviceJets : ℕ}
    (windows : ∀ a ∈ schedule.answers,
      WindowServesRoomsWith V.chart V.mark V.order V.power near depth serviceJets (P.admission a))
    (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (embed : PreparedHistoryEmbedding P near D.pathSupply)
    (rate : D.uniform_forward_anchors.rateConstant = 2)
    (certify : ∀ a ∈ schedule.answers, ∀ T : ControlledHistoryFamily D (P.working a),
      (∀ i, ∃ h : PreparedTrackedState near P, h.answer = a ∧ T.history i = embed.history h) →
      WindowTrackedFamily V near growth T.family T.evaluation → D.uniform_forward_anchors.certified (P.working a) T)
    (power : ℝ) (low : 2 < power) (high : power ≤ V.power) :
    ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (sideFloor : ℝ) (ceil : Fin m → ℝ)
      (lead angle weight decay : ℝ), IsOpen U ∧ complexify b ∈ U ∧ (∀ j, 0 < ceil j) ∧
      0 ≤ lead ∧ 0 < angle ∧ 0 < decay ∧ WindowNegativeLabelValuesFromWhere V.mark U jets sideFloor ceil
        lead angle weight power decay sign p α (C := C) (NegativeLabelMarkedAdmission (C := C) V.power) := by
  let R := P.admission seed
  obtain ⟨oldLead, nonnegative, service⟩ := windows seed schedule.seed_mem
  obtain ⟨side, serves⟩ := service R (PacketRequest.SameBeforeCeiling.refl _) (fun _ => le_rfl)
  let record (S : SelectedHistoryFamily D.pathSupply 2 (P.working seed)) :=
    D.uniform_forward_anchors.certified (P.working seed) (S.castRate rate.symm)
  have register : PreparedWindowRecording P near seed record := by
    intro Q
    let history (q : ℕ) := embed.history (Q.member q)
    let states (q : ℕ) := embed.state (Q.member q)
    let T := Q.select history states
    have stored : ∀ i, ∃ h : PreparedTrackedState near P,
        h.answer = seed ∧ T.history i = embed.history h := fun i => ⟨Q.member i, rfl, rfl⟩
    have tracked : WindowTrackedFamily V near growth T.family T.evaluation := Q.tracked
    exact ⟨history, states, certify seed schedule.seed_mem (T.castRate rate.symm)
      (by simpa only [SelectedHistoryFamily.castRate_history] using stored) (tracked.castRate rate.symm)⟩
  obtain ⟨need, lag, points⟩ := cofinalWindowSeedsWithControls_withRecording P seed regime serves
    nonnegative backgrounds roomWithin neighbourhood ten record register
  refine exists_negativeLabelValues_of_recordedSchedule V near D P tails regime cutoffs seed ν positive negative
    joinless sign p hp α prefix_eq earlier schedule ?_ neighbourhood roomWithin nonnegative serves backgrounds
    (pointOrder := need) (Dfix := lag) ?_ power low high
  · intro a used word
    exact recordedCutoffContinuation_of_fittedWindow V near D P a word embed neighbourhood regime backgrounds
      (windows a used) (certify a used)
  · intro W ι A carried s s0 reference fit weight angles jet taylor buffer explicit marks lifts
    exact CofinalWindowSeedsWithControls.ofRateEq rate (points reference fit weight angles jet taylor buffer explicit marks lifts)

#print axioms exists_negativeLabelValues_of_recordedSchedule
#print axioms exists_negativeLabelValues_of_fittedWindowStore

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
