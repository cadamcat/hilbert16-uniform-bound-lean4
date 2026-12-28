import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Tools.JointLawAdditionalSampleHistories
import Hilbert16.CleanRoom.Tools.JointLawRetainedTransitionAvailability
import Hilbert16.CleanRoom.Tools.JointLawWeakenedHistorySupply
import Hilbert16.CleanRoom.Tools.JointLawWeakeningSampleLift
import Hilbert16.ExponentialMonomial.MonomialAvailability
import Hilbert16.FramePolynomial.RequestBoundsRestriction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomWeakening
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Complex samples on already continued evaluations -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {data : PacketData C}
  {R Q : PacketRequest m n k b} {ι : Type}

/-- Keep the original label growth on the exact weakened family even
when its smaller request lowers the Taylor order.
Sources: 03-separation.tex:91–112,149–172; 04-calculus.tex:95–109,288–304. -/
theorem _root_.Hilbert16.Blueprint.PacketLabelGrowth.onFullRoomWeakening
    {U W L : PacketRequest m n k b} {A : ControlledPacketTests F b W ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {K : ℝ}
    (growth : PacketLabelGrowth A E L K) (fit : U.Refines W) :
    PacketLabelGrowth (fullRoomWeakenFamily A fit A.commonBound le_rfl)
      (fullRoomWeakenEvaluation A fit A.commonBound le_rfl E) L K := by
  let B := fullRoomWeakenFamily A fit A.commonBound le_rfl
  obtain ⟨H, comparison, estimates⟩ := growth
  have room (i : ι) := (A.test i).ownerRegion_weaken_subset fit
  have window (i : ι) {u : ℝ} (h : (B.test i).InWindow H u) : (A.test i).InWindow H u :=
    RequestBoundsRestriction.inWindow_refines fit le_rfl rfl h
  refine ⟨H, comparison, ?_, ?_, ?_, ?_⟩
  · intro i sign j α word hw z inside
    exact estimates.raw_growth i sign j α word hw z
      ⟨⟨room i sign j .band inside.1.1, window i inside.1.2⟩,
        PacketTest.mainDemandAt_mono (room i) inside.2⟩
  · intro i sign j α word hw z inside demand
    exact estimates.side_growth i sign j α word hw z
      ⟨room i sign j .fringe inside.1, window i inside.2⟩
      (PacketTest.mainDemandAt_mono (room i) demand)
  · intro i sign j α l requested word hw z inside time demand
    exact estimates.background_raw_growth i sign j α l requested word hw z
      (room i sign j .band inside) (window i time) (PacketTest.backgroundDemandAt_mono (room i) demand)
  · intro i sign j α l requested word hw z inside time demand
    exact estimates.background_raw_side i sign j α l requested word hw z
      (room i sign j .fringe inside) (window i time) (PacketTest.backgroundDemandAt_mono (room i) demand)

private abbrev withWeakenedHistories (supply : PacketPathSupply C data) : PacketPathSupply C data :=
  supply.withContinuedStates (fun state => ∃ h : WeakenedPacketHistory supply, h.state = state)
    (WeakenedPacketHistory.statesContinue (V := supply))

private theorem withWeakenedHistories_growth (supply : PacketPathSupply C data)
    (growth : AvailabilityLabelGrowth supply data.uniform_forward_anchors.growthBound) :
    AvailabilityLabelGrowth (withWeakenedHistories supply) data.uniform_forward_anchors.growthBound := by
  apply PacketAvailability.withContinuedStates_growth supply (WeakenedPacketHistory.statesContinue (V := supply)) growth
  intro state member U fit
  obtain ⟨h, rfl⟩ := member
  exact (growth h.native U (fit.trans h.paid.refines)).onFullRoomWeakening h.paid.refines

/-- An evaluated family with already continued input histories yields
a complex lift at the weaker ready output request. Its histories
continue from restrictions of the same original native states.
The construction chooses the common control on the complete weakened
family before reading the observations.
Sources: 03-separation.tex:91–112,142–172,191–205,1211–1287;
04-calculus.tex:34–77,95–158,223–241,695–713,751–817. -/
theorem sampleLifts_onExistingHistories
    (A : ControlledPacketTests F b (data.plan Q).working ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (fit : PaysFiniteRequest (data.plan R).working (data.plan Q).working)
    (joins : (data.plan Q).working.retainedJoins = (data.plan R).working.retainedJoins)
    (covers : A.Covers (data.plan R).comparisons)
    (order : data.coherenceOrder ≤ (data.plan R).working.jetOrder)
    (supply : PacketPathSupply C data) (history : ι → supply.History)
    (growth : AvailabilityLabelGrowth supply data.uniform_forward_anchors.growthBound)
    (requests : ∀ i, (supply.state (history i)).request = (data.plan Q).working)
    (tests : ∀ i, HEq ((supply.state (history i)).family.test ()) (A.test i))
    (marks : ∀ i, ((supply.state (history i)).evaluation ()).lift = (E i).lift)
    (atoms : List (PacketAtom C)) :
    ∃ K : ComplexPathLiftControl, ∀ points : ι → ℂ,
      (∀ i, (A.test i).workingAnchor ≤ (points i).re) →
      (∀ i, A.threshold.Ready (A.test i).path (points i).re) →
      (∀ i a, a ∈ atoms → points i ∈ a.domain (E i)) →
      ∃ L : ComplexPacketLiftFamily A E atoms points K, L.request = R ∧ LiftedPrefix L ∧
        HEq L.family (fullRoomWeakenFamily A fit.refines A.commonBound le_rfl) ∧
        HEq L.evaluation (fullRoomWeakenEvaluation A fit.refines A.commonBound le_rfl E) ∧
        (∀ i, (L.family.test i).ordinary.value = (A.test i).ordinary.value) ∧
        ∀ i, (L.family.test i).ordinary.real_reference = (A.test i).ordinary.real_reference := by
  let view (i : ι) : WeakenedPacketHistory supply :=
    ⟨history i, (data.plan R).working, (requests i).symm ▸ fit, (congrArg PacketRequest.retainedJoins (requests i)).trans joins⟩
  let stored (i : ι) : (withWeakenedHistories supply).History :=
    Sum.inr ⟨(view i).state, ⟨view i, rfl⟩⟩
  have weakened (i : ι) :
      HEq (((withWeakenedHistories supply).state (stored i)).family.test ()) ((A.test i).weaken fit.refines) :=
    packetTest_weaken_heq (requests i) rfl (tests i) (view i).paid.refines fit.refines
  exact liftsOnWeakenedEvaluation A E fit.refines covers order (withWeakenedHistories supply) stored
    (withWeakenedHistories_growth supply growth) (fun _ => rfl) weakened marks atoms

#print axioms PacketLabelGrowth.onFullRoomWeakening
#print axioms sampleLifts_onExistingHistories

end Hilbert16.CleanRoom.JointGrowth
