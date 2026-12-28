import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.SourceResponses
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LabelGrowthShape
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.SelectedReplyPrecision
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawListRateFamily
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomBounds
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomChange
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.RequestRooms.AngularRooms
set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {ι : Type}
  {V : ServedChart C} {L : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}

theorem ListReplyWithPrecision.member {W : ListRequest m n k v b} {A : ControlledPacketTests F b W.controls ι}
    {cuts : ∀ e, WorkingCuts (L e).core (W.member e)}
    {seed : ∀ e i, PacketFlagEvaluation (L e).core ((A.withItems (W.items e)).test i)}
    {Good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k))} {sourceLow joinLow : Fin v → ℝ} (reply : ListReplyWithPrecision W A L cuts seed G Good sourceLow joinLow) (e : Fin v) :
    ScalarReplyWithPrecision (W := W.member e) (A.withItems (W.items e)) (cuts e) (seed e) (G e)
      (sourceLow e) (joinLow e) := by
  obtain ⟨J, precision, lift, cutoff, chosen, background, grows, far, common, ready, _⟩ := reply
  let source := sourceResponseOfBounds (J.bounds e)
  let O : FlagPacketResponse (A.withItems (W.items e)) (seed e) :=
    { source with
      cutoff_overlap := cutoff e
      lifts := fun i sign j => congrFun (congrFun (lift e i) sign) j }
  refine ⟨O, precision e, rfl, ⟨chosen e, background e⟩, grows e, far, common, fun i z target => ⟨fun after sign j => ?_, ?_⟩,
    J.own_losses e⟩
  · exact lt_of_eq_of_lt ((((A.withItems (W.items e)).test i).geometry.common_start sign j).trans
      ((A.withItems (W.items e)).test i).geometry_backstep) after
  · exact J.bounds_ready e i z.re (ready i z target)


variable {W : PacketRequest m n k b} {O : OrdinaryRoom n b}
  {growth : PacketRequest m n k b → ℝ}

theorem ScalarReplyWithPrecision.onOrdinaryRoom {A : ControlledPacketTests F b W ι} {cuts : WorkingCuts Out W}
    {seed : ∀ i, PacketFlagEvaluation Out (A.test i)} (shape : ∀ P Q, P.SameGrowthShape Q → growth P = growth Q)
    (range : PacketFamilyOrdinaryRange A O) {source join : ℝ}
    (reply : ScalarReplyWithPrecision A cuts seed growth source join) :
    ScalarReplyWithPrecision (W := W.withRoom O) (packetFamilyOnOrdinaryRoom A O range) (cuts.onRoom O)
      (fun i => flagOnOrdinaryRoom A O range i (seed i)) growth source join := by
  obtain ⟨answer, precision, family, planned, grows, far, common, targets, losses⟩ := reply
  have receipts := responseOnOrdinaryRoom_forward range answer targets losses
  refine ⟨responseOnOrdinaryRoom range answer, precision, ?_, planned, fun Q held => ?_, far, common, receipts.1, receipts.2⟩
  · have moved (B : ControlledPacketTests F b W ι) (eq : B = A) (r : PacketFamilyOrdinaryRange B O) :
        packetFamilyOnOrdinaryRoom B O r = packetFamilyOnOrdinaryRoom A O range := by
      subst eq
      rfl
    exact moved _ family _
  · have supported : (Q.withRoom W.ordinary).Refines W := held.onOrdinaryRoom W.ordinary
    have same : (Q.withRoom W.ordinary).SameGrowthShape Q := ⟨rfl, rfl, rfl, rfl⟩
    exact labelGrowthOnOrdinaryRoom (range.on_response answer)
      (PacketLabelGrowth.of_sameShape same.symm ((shape _ Q same) ▸ grows _ supported))

theorem scalarReplyWithPrecision_inSmallerRoom {chart : FamilyCarrier C} (cuts : WorkingCuts Out W)
    (shape : ∀ P Q, P.SameGrowthShape Q → growth P = growth Q) (large : O.larger ⊆ W.ordinary.larger)
    {source join : ℝ} (reply : ∀ (ι : Type) (A : ControlledPacketTests F b W ι), A.InAngularRooms → chart.Carries A →
      ∀ seed : ∀ i, PacketFlagEvaluation Out (A.test i), ScalarReplyWithPrecision A cuts seed growth source join)
    (ι : Type) (A : ControlledPacketTests F b (W.withRoom O) ι) (angular : A.InAngularRooms) (carried : chart.Carries A)
    (seed : ∀ i, PacketFlagEvaluation Out (A.test i)) : ScalarReplyWithPrecision A (cuts.onRoom O) seed growth source join := by
  let range : PacketFamilyOrdinaryRange A W.ordinary := PacketFamilyOrdinaryRange.of_box_subset A W.ordinary large
  let B : ControlledPacketTests F b W ι := packetFamilyOnOrdinaryRoom A W.ordinary range
  let flags : ∀ i, PacketFlagEvaluation Out (B.test i) := fun i => flagOnOrdinaryRoom A W.ordinary range i (seed i)
  have held : chart.Carries B := ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
  have back : PacketFamilyOrdinaryRange B O := PacketFamilyOrdinaryRange.of_box_subset A O Subset.rfl
  exact (reply ι B angular held flags).onOrdinaryRoom shape back


#print axioms ListReplyWithPrecision.member
#print axioms ScalarReplyWithPrecision.onOrdinaryRoom
#print axioms scalarReplyWithPrecision_inSmallerRoom

end Hilbert16.CleanRoom.JointGrowth
