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
import Hilbert16.CleanRoom.Calculus.AngularNegativeLabelThroughMarks
import Hilbert16.CleanRoom.Calculus.AngularPairedAtMarkedRecut
import Hilbert16.CleanRoom.Calculus.AngularSelectedDonorRead
import Hilbert16.CleanRoom.Calculus.AngularWorkingPrefixState
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.ReservedLabelEstimate
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedRootRead
import Hilbert16.CleanRoom.Calculus.ReservedWindowRootFits
import Hilbert16.CleanRoom.Calculus.ScheduledChildContour
import Hilbert16.CleanRoom.Calculus.ScheduledCutoffSuccessors
import Hilbert16.CleanRoom.Calculus.ScheduledPhaseChoices
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledWorkingPrefix
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TerminalWorkingTail
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowWorkingLabelValue
import Hilbert16.CleanRoom.Calculus.ZeroLeafCofinalReach
import Hilbert16.CleanRoom.Calculus.ZeroLeafEarlierNumbers
import Hilbert16.CleanRoom.Calculus.ZeroLeafLabelValues
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingEarlierNumbers
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingLabelData
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawWindowLiftReference
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.SuccessorFamilies
/-! # The negative label estimate on a scheduled scalar

The finite choices precede the numerical contours. Each estimate
uses the recorded scalar answer at the chosen occurrence and the
certified histories of the same calculation.
Source: `03-separation.tex:1053–1115,1211–1255,1335–1354`;
`04-calculus.tex:34–77,407–432,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus Cleanup
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {carrier : FamilyCarrier C}
  {growth : PacketRequest m n k b → ℝ}

set_option maxHeartbeats 6500000 in
/-- Read the fixed earlier label on every marked seed at the selected
prepared answer. All constants here concern one finite label. -/
theorem exists_workingNegativeLabel_of_scheduledData
    (V : ServedChart C) (near : Set (ComplexSpace n)) (D : PacketData C)
    (P : ScheduledScalarData V.carrier C growth)
    (tails : TrackedCertificatesOnTails V near D growth) (regime : PacketRegimeWitness C)
    (cutoffs : ∀ a angles, P.PreciseAtWithCutoffs a angles 0 0)
    (seed : P.Answer) (ν : Retest.FlagExponent m)
    (positive : C.tree.array.IsPositive)
    (negative : ∃ j : Fin m, (∀ i < j, exponentCoordinates m ν i = 0) ∧ exponentCoordinates m ν j < 0)
    (joinless : (P.working seed).retainedJoins = ∅)
    (extra : Fin m → ℝ) (extra0 : ∀ j, 0 < extra j) (seedSide power : ℝ)
    (low : 2 < power) (high : power ≤ V.power) (p : Fin m) (hp : p.val + 1 < m)
    (a : ℝ) (earlier : a ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p))
    (schedule : ScheduledNegativeLabel P seed (exponentCoordinates m ν) p a)
    (recorded : ∀ answer ∈ schedule.answers, [] ∈ (P.working answer).derivatives → ScheduledCutoffContinuation V near D P answer) :
    let R₀ := P.working seed
    let ell := exponentCoordinates m ν
    ∃ (lead angle weight decay : ℝ), 0 ≤ lead ∧ 0 < angle ∧ 0 < decay ∧
      ∀ S : ControlledHistoryFamily D R₀,
        D.uniform_forward_anchors.certified R₀ S →
        WindowTrackedFamily V near growth S.family S.evaluation →
        PreparedWindowSeedControls V near S.family seedSide → ClockValuesAtMost S.family.threshold 0 →
        Nonempty (WorkingLabelRead S p ell a hp lead angle weight power decay) := by
  classical
  dsimp only
  let R₀ := P.working seed
  let ell := exponentCoordinates m ν
  let parent := schedule.parent
  obtain ⟨advance, clock, side, eps, advance0, clock0, bounds, joins, sameRoom, enter⟩ :=
    exists_workingPrefix_of_scheduledData V near D P tails regime cutoffs seed ν positive negative joinless extra extra0
      seedSide power low high schedule.prefixSchedule (fun k used word => recorded k (schedule.prefix_mem used) word)
  let R := P.working parent
  let O := R₀.ordinary
  have room : O.larger ⊆ R.ordinary.larger := by rw [sameRoom]
  have earlierOfEarlier (c : ℝ) (hc : c ∈ earlierChildSet C p ell a) : c ∈ earlierChildSet C p ell (ell p) := by
    have below : c < a := hc.2
    exact ⟨hc.1, below.trans (show a < ell p from earlier.2)⟩
  have allZero (c : ℝ) (hc : c ∈ earlierChildSet C p ell (ell p)) :
      ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c) :=
    earlier_zeroSubtree_of_firstNegative positive negative p c hc.2
  obtain ⟨prior, pass⟩ := exists_workingEarlier_of_scheduledSelections V near D P tails regime cutoffs parent p ell a hp O room
    eps extra (fun j => (bounds j).1) extra0 (fun j _ => (bounds j).2) joins clock side power clock0 low high
    schedule.earlier (fun c used => recorded _ (schedule.earlier_mem used) (schedule.earlier c used).phase)
    (fun c hc => allZero c (earlierOfEarlier c hc))
  let number (t : ℝ) : EarlierUpgradeNumbers :=
    if c : t ∈ earlierChildSet C p ell a then prior t c else ⟨1, 1, 0, one_pos, one_pos⟩
  have before (j : Fin m) (held : j ∈ R.retainedJoins) : j < p := by
    rw [joins] at held
    exact (Finset.mem_filter.mp held).2
  have closed (i j : Fin m) (order : i ≤ j) (held : j ∈ R.retainedJoins) : i ∈ R.retainedJoins := by
    rw [joins]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, order.trans_lt (before j held)⟩
  have fresh : p ∉ R.retainedJoins := fun h => lt_irrefl p (before p h)
  obtain ⟨B, donorAnswer, _⟩ := ScheduledPhaseSelection.exists_childContourOn V near D P parent p ell a hp
    schedule.donor (cutoffs schedule.donor.answer) eps extra
    (fun j => (bounds j).1) extra0 (fun j _ => (bounds j).2) fresh number
  obtain ⟨n, shift, weight, _, timed, donor⟩ := B.exists_workingDonor
    (donorAnswer.symm ▸ recorded _ schedule.donor_mem schedule.donor.phase) tails regime
    (allZero a earlier) O room closed clock side power clock0 low high
  refine ⟨advance + n.clock, n.angle / 2, weight + 3, n.precision, add_nonneg advance0 timed,
    half_pos n.positive_angle, n.positive_precision, ?_⟩
  intro S certified tracked seedFit clocks
  apply selectedWorkingLabelRead_of_donor_onSeed a hp R₀ R O clock side power 0 eps advance shift n.clock weight n.precision n.angle
    ?_ (enter S certified tracked seedFit clocks)
  intro Q state
  obtain ⟨N, Q', upgrades, firstTail, kept, earlierPaid⟩ := pass Q state
  have paid (c : ℝ) (hc : c ∈ earlierChildSet C p ell a) : (number c).PaysWorking (upgrades c hc) := by
    simpa only [number, dite_eq_left hc] using earlierPaid c hc
  obtain ⟨M, J, T, D₁, D₂, U, secondTail, donorTail, _, measured, previous, geometry⟩ := donor Q' kept upgrades paid
  have align : CofinalRoomAdvance Q.source Q'.source N 0 := by
    simpa only [Nat.add_zero] using (CofinalRoomAdvance.refl Q.source).on_working_prefix_tail firstTail
  refine ⟨M + N, J, T, D₁, D₂, U, ?_, donorTail, measured.1, measured.2.1, measured.2.2, ?_, geometry⟩
  · simpa only [Nat.add_assoc] using firstTail.trans secondTail
  · simpa only [zero_add] using align.trans previous

set_option maxHeartbeats 6500000 in
/-- Read the scheduled negative label on the same complex inputs and
marks as the original response. -/
theorem exists_negativeLabelValues_of_scheduledData
    (V : ServedChart C) (near : Set (ComplexSpace n)) (D : PacketData C)
    (P : ScheduledScalarData V.carrier C growth)
    (tails : TrackedCertificatesOnTails V near D growth) (regime : PacketRegimeWitness C)
    (cutoffs : ∀ a angles, P.PreciseAtWithCutoffs a angles 0 0)
    (seed : P.Answer) (ν : Retest.FlagExponent m)
    (positive : C.tree.array.IsPositive)
    (negative : ∃ j : Fin m, (∀ i < j, exponentCoordinates m ν i = 0) ∧ exponentCoordinates m ν j < 0)
    (joinless : (P.working seed).retainedJoins = ∅)
    (sign : Bool) (p : Fin m) (hp : p.val + 1 < m) (α : Space (p.val + 1))
    (prefix_eq : prefixCoefficients (exponentCoordinates m ν) p = Fin.init α)
    (earlier : α (Fin.last p.val) ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p))
    (schedule : ScheduledNegativeLabel P seed (exponentCoordinates m ν) p (α (Fin.last p.val)))
    (recorded : ∀ answer ∈ schedule.answers, [] ∈ (P.working answer).derivatives → ScheduledCutoffContinuation V near D P answer)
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
      (lead angle weight decay : ℝ), IsOpen U ∧ Hilbert16.Blueprint.complexify b ∈ U ∧ (∀ j, 0 < ceil j) ∧
      0 ≤ lead ∧ 0 < angle ∧ 0 < decay ∧ WindowNegativeLabelValuesFromWhere V.mark U jets sideFloor ceil
        lead angle weight power decay sign p α (C := C) (NegativeLabelMarkedAdmission (C := C) V.power) := by
  let R := P.admission seed
  let ceil j := R.maximumJoinEpsilon j / 4
  let ell := exponentCoordinates m ν
  obtain ⟨advance, angle, weight, decay, _, angle0, decay0, selected⟩ :=
    exists_workingNegativeLabel_of_scheduledData V near D P tails regime cutoffs seed ν positive negative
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

/-- The exact bounded states of the finite schedule belong to one
native datum, with its certification on the reached families. -/
def ScheduledHistoryStore (V : ServedChart C) (near : Set (ComplexSpace n))
    (P : ScheduledScalarData V.carrier C growth) (seed : P.Answer)
    {ell : Space m} {p : Fin m} {a : ℝ} (schedule : ScheduledNegativeLabel P seed ell p a)
    (depth : RayDepth V.chart) (jets : ℕ) :
    Prop :=
  ∃ D : PacketData C, TrackedCertificatesOnTails V near D growth ∧
    (∀ h ∈ schedule.answers, [] ∈ (P.working h).derivatives → ScheduledCutoffContinuation V near D P h) ∧
    ∃ (side lead : ℝ) (need : ℕ) (lag : ℝ), 0 ≤ lead ∧
      WindowServesRoomsAt V.chart V.mark V.order V.power near depth jets (P.admission seed) side lead ∧
      ∀ {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
        {carried : V.Carries A} {s : ℝ} {s0 : 0 < s}, WindowLiftReference depth A carried s0 →
        W.ordinary.larger ⊆ (P.admission seed).ordinary.smaller → side ≤ W.minimumSideWeight →
        (∀ j, 4 * W.maximumJoinEpsilon j ≤ (P.admission seed).maximumJoinEpsilon j) →
        need ≤ W.jetOrder → need ≤ W.taylorOrder → (∀ i, (A.test i).geometry.bufferPower ≤ 8) →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - W.backstep)) →
        ∀ marks : ι → Bool → Fin m → Tag, (∀ i, marks i = V.mark (A.test i).path.freeLog) →
        CofinalWindowSeedsWithControls D.pathSupply D.uniform_forward_anchors.rateConstant V near growth
          A marks (P.working seed) (s + lag) side (D.uniform_forward_anchors.certified (P.working seed))

#print axioms exists_workingNegativeLabel_of_scheduledData
#print axioms exists_negativeLabelValues_of_scheduledData
#print axioms ScheduledHistoryStore

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
