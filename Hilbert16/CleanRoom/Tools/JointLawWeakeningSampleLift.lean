import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.RetargetedSourceEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawPolynomialReplySampleHistory
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomWeakening
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Samples on weakened tests with already continued histories -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {data : PacketData C}
  {R Q : PacketRequest m n k b} {ι : Type}

/-- An evaluated family that already has continued histories at the
weaker planned request retains every sample past its working anchor.
The control is read on the whole weakened family before the sample
points. Restricting the backward cut preserves the actual ordinary
functions, atom germs, and all incident bands at those points.
Sources: 03-separation.tex:91–112,142–172,1211–1218;
04-calculus.tex:34–77,95–127,223–241,695–713,751–817. -/
theorem liftsOnWeakenedEvaluation
    (A : ControlledPacketTests F b (data.plan Q).working ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (fit : (data.plan R).working.Refines (data.plan Q).working)
    (covers : A.Covers (data.plan R).comparisons)
    (order : data.coherenceOrder ≤ (data.plan R).working.jetOrder)
    (supply : PacketPathSupply C data) (history : ι → supply.History)
    (growth : AvailabilityLabelGrowth supply data.uniform_forward_anchors.growthBound)
    (requests : ∀ i, (supply.state (history i)).request = (data.plan R).working)
    (tests : ∀ i, HEq ((supply.state (history i)).family.test ()) ((A.test i).weaken fit))
    (marks : ∀ i, ((supply.state (history i)).evaluation ()).lift = (E i).lift)
    (atoms : List (PacketAtom C)) :
    ∃ K : ComplexPathLiftControl, ∀ points : ι → ℂ,
      (∀ i, (A.test i).workingAnchor ≤ (points i).re) →
      (∀ i, A.threshold.Ready (A.test i).path (points i).re) →
      (∀ i a, a ∈ atoms → points i ∈ a.domain (E i)) →
      ∃ L : ComplexPacketLiftFamily A E atoms points K, L.request = R ∧ LiftedPrefix L ∧
        HEq L.family (fullRoomWeakenFamily A fit A.commonBound le_rfl) ∧
        HEq L.evaluation (fullRoomWeakenEvaluation A fit A.commonBound le_rfl E) ∧
        (∀ i, (L.family.test i).ordinary.value = (A.test i).ordinary.value) ∧
        ∀ i, (L.family.test i).ordinary.real_reference = (A.test i).ordinary.real_reference := by
  let B := fullRoomWeakenFamily A fit A.commonBound le_rfl
  let G := fullRoomWeakenEvaluation A fit A.commonBound le_rfl E
  let K := ControlledPacketTests.complexSampleControl B
  refine ⟨K, fun points anchors ready domains => ?_⟩
  have past (i : ι) : (A.test i).workingAnchor - (data.plan R).working.backstep < (points i).re :=
    (sub_lt_self _ (data.plan R).working.backstep_positive).trans_le (anchors i)
  let L : ComplexPacketLiftFamily A E atoms points K := {
    request := R
    family := B
    evaluation := G
    covers := covers
    order := order
    supply := supply
    history := history
    history_request := requests
    history_test := tests
    history_lifts := marks
    freeLog := fun _ => rfl
    jets := fun _ => ⟨rfl, rfl, fun _ _ _ => rfl⟩
    input := fun _ => rfl
    anchor := anchors
    ready := ready
    common_bound := le_rfl
    small_jets := fun _ _ => le_rfl
    geometry_error := fun _ => le_rfl
    polylog_bound := B.polylog_bound
    buffer_bound := B.buffer_bound
    domains := fun i a used => PacketAtom.mem_domain_weaken (E i) fit a (domains i a used) (past i)
    germs := by
      intro i a used left right
      have mark := (fullRoomWeakenEvaluation_atom A fit A.commonBound le_rfl E i a).2.1
      let retained : RepresentativeAt a.function (a.evaluation (E i)).lift ((A.test i).input (points i)) :=
        ⟨right.representative, right.contains, right.same_lift.trans mark⟩
      exact left.same_germ retained }
  refine ⟨L, rfl, ⟨growth, ?_⟩, HEq.rfl, HEq.rfl, fun _ => rfl, fun _ => rfl⟩
  intro i sign j present
  exact (A.test i).mem_weaken_domain fit present (past i)

#print axioms liftsOnWeakenedEvaluation

end Hilbert16.CleanRoom.JointGrowth
