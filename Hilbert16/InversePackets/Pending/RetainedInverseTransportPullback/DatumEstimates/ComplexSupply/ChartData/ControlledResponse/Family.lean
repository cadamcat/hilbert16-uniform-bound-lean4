import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ControlledPacketStartRestriction
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftSubRooms
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthSubRooms
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ControlledResponse.ChartCut
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ControlledResponse.FamilyCertificate
/-! # A controlled response family with retained ordinary tests -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.InversePackets.DatumEstimates.ControlledResponse
open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {B : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (B.test i)}

/-- Move starts farther, retain the original ordinary tests, and cut the outer
room boundaries. All family constants remain common.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
theorem narrowedResponse_exists_retaining_samples (rs : FlagPacketResponse B seed) :
    ∃ W : NarrowedResponse rs, ∀ i sign j z,
      z ∈ ((rs.family.test i).geometry.room sign j).domain →
      (W.family.test i).geometry.commonStart < z.re →
      (j.val = 0 → -(1 / (rs.family.test i).path.rate j z.re) < signedHeight sign z) →
      signedHeight sign z < ((rs.family.test i).geometry.room sign j).side z.re + 2 *
        (1 / ((rs.family.test i).geometry.constant * (rs.family.test i).path.rate j z.re *
          (1 + (rs.family.test i).path.referenceLog j z.re) ^ max (rs.family.test i).geometry.bufferPower 6)) →
      z ∈ ((W.family.test i).geometry.room sign j).domain := by
  classical
  let s := fun i => max (rs.family.test i).geometry.commonStart (B.test i).geometry.commonStart
  let a := fun i => max (rs.family.test i).workingAnchor (B.test i).workingAnchor
  have hback (i : ι) : s i = a i - R.backstep := by
    change max (rs.family.test i).geometry.commonStart (B.test i).geometry.commonStart =
      max (rs.family.test i).workingAnchor (B.test i).workingAnchor - R.backstep
    rw [(rs.family.test i).geometry_backstep, (B.test i).geometry_backstep, max_sub_sub_right]
  obtain ⟨Q⟩ := controlledPacket_startRestriction_exists rs.family s a
    (fun _ => le_max_left _ _) (fun _ => le_max_left _ _) hback
  choose G hstart hdet hweight hpower hepsilon hconstant herror horder hpoly hbuffer
    hsideDefining hrooms houter hlower hsamples using
      fun i => exists_retained_chartCut_with_samples (Q.family.test i).geometry
  have hdomainQ (i : ι) (sign : Bool) (j : Fin m) :
      ((G i).room sign j).domain ⊆ ((Q.family.test i).geometry.room sign j).domain :=
    (hrooms i sign j).2.2.2
  have hdomainB (i : ι) (sign : Bool) (j : Fin m) :
      ((G i).room sign j).domain ⊆ ((B.test i).geometry.room sign j).domain := by
    intro z hz
    have hzQ := hdomainQ i sign j hz
    rw [(Q.tests i).domains sign j] at hzQ
    exact rs.domain_subset i sign j hzQ.1
  have hanchor (i : ι) : (B.test i).workingAnchor ≤ (Q.family.test i).workingAnchor := by
    rw [(Q.tests i).anchor]
    exact le_max_right _ _
  let test : ι → PacketTest F n b R := fun i => {
    path := (Q.family.test i).path
    ordinary := (B.test i).ordinary
    workingAnchor := (Q.family.test i).workingAnchor
    working_anchor_after_tuning := (Q.family.test i).working_anchor_after_tuning
    geometry := G i
    geometry_order := by rw [horder i]; exact (Q.family.test i).geometry_order
    side_weight_guard := by rw [hweight i]; exact (Q.family.test i).side_weight_guard
    join_epsilon_guard := by rw [hepsilon i]; exact (Q.family.test i).join_epsilon_guard
    full_ordinary_range := fun sign j z hz _ => (B.test i).room_ordinary_range (hdomainB i sign j hz)
    backstep_room := (B.test i).backstep_room.trans (sub_le_sub_right (hanchor i) _)
    path_backstep := (Q.family.test i).path_backstep
    geometry_backstep := (hstart i).trans (Q.family.test i).geometry_backstep }
  have hvalue (i : ι) : (test i).ordinary.value = (Q.family.test i).ordinary.value := by
    change (B.test i).ordinary.value = _
    rw [(Q.tests i).ordinary]
    exact (rs.same_inputs i).2.2.2.2.2
  let family : ControlledPacketTests F b R ι := {
    test := test
    ordinary_forward_strip := by
      intro i z hz hf hw
      change (G i).commonStart < z.re at hz
      rw [hstart i, (Q.tests i).start] at hz
      exact B.ordinary_forward_strip i z ((le_max_right _ _).trans_lt hz)
        ((sub_le_sub_right (hanchor i) _).trans hf) hw
    ordinary_room_width := fun i sign j z hz => B.ordinary_room_width i sign j z (hdomainB i sign j hz)
    startFloor := Q.family.startFloor
    start_floor := by
      intro i sign j hj
      change (Q.family.test i).path.anchor - Q.family.startFloor ≤ ((G i).room sign j).start
      rw [(G i).common_start, hstart i]
      simpa only [(Q.family.test i).geometry.common_start] using Q.family.start_floor i sign j hj
    anchorFloor := Q.family.anchorFloor
    anchor_floor := Q.family.anchor_floor
    polylogBound := Q.family.polylogBound
    polylog_bound := fun i => by rw [hpoly i]; exact Q.family.polylog_bound i
    bufferBound := max Q.family.bufferBound 6
    buffer_bound := fun i => by rw [hbuffer i]; exact max_le_max (Q.family.buffer_bound i) le_rfl
    free_rules := Q.family.free_rules
    cap_control := Q.family.cap_control
    commonBound := max B.commonBound Q.family.commonBound
    commonBound_positive := B.commonBound_positive.trans_le (le_max_left _ _)
    smallJets := B.smallJets
    threshold := Q.family.threshold
    logarithm_comparisons := Q.family.logarithm_comparisons
    speed_comparisons := Q.family.speed_comparisons
    gap_comparisons := Q.family.gap_comparisons
    speed_gap_comparisons := Q.family.speed_gap_comparisons
    comparisons_diverge := Q.family.comparisons_diverge
    ordinary_jet_bound := fun i j order ho u hu hf =>
      (B.ordinary_jet_bound i j order ho u hu ((sub_le_sub_right (hanchor i) _).trans hf)).trans
        (le_max_left _ _)
    positive_jet_small := fun L i j a hpos ha u hu hf hL =>
      B.positive_jet_small L i j a hpos ha u hu ((sub_le_sub_right (hanchor i) _).trans hf) (by
        have hp : (Q.family.test i).path.anchor = (B.test i).path.anchor := by
          rw [(Q.tests i).path]
          exact ((rs.same_inputs i).2.2.2.2.1).symm
        change |u - (Q.family.test i).path.anchor| ≤ L at hL
        rwa [hp] at hL)
    backgroundControl := Q.family.backgroundControl
    background_domain := fun i sign j l z hz =>
      Q.family.background_domain i sign j l ⟨hdomainQ i sign j hz.1, hz.2⟩
    background_value := by
      intro i sign j l z hz
      change (Q.family.backgroundControl i sign j l).value z = _
      rw [hdet i]
      exact Q.family.background_value i sign j l (hdomainQ i sign j hz)
    background_reference := Q.family.background_reference
    background_bound := fun i sign j l => (Q.family.background_bound i sign j l).trans (le_max_right _ _)
    geometry_bound := fun i => by rw [hconstant i]; exact (Q.family.geometry_bound i).trans (le_max_right _ _)
    geometry_error := Q.family.geometry_error
    geometry_error_bound := fun i u hf => by
      rw [herror i]
      exact Q.family.geometry_error_bound i u hf
    individual_return := B.individual_return
    ordinary_room_growth := OrdinaryRoomGrowth.of_sub_rooms Q.family.ordinary_room_growth test
      (fun _ => rfl) hvalue (fun i => heq_of_eq (hdet i))
      (fun i sign j z hz => hdomainQ i sign j hz) Q.family.threshold (fun _ _ h => h)
      (fun _ => le_rfl)
    ordinary_room_drift := OrdinaryRoomDrift.of_sub_rooms B.ordinary_room_drift test id
      (fun _ => rfl) (fun _ => rfl) (fun i sign j z hz => hdomainB i sign j hz)
      (fun i => sub_le_sub_right (hanchor i) _)
    ordinary_derivative_taylor := B.ordinary_derivative_taylor.restrict id
      (fun _ => rfl) (fun _ => rfl) hdomainB le_rfl }
  let W : NarrowedResponse rs := {
    family := family
    path := fun i => (Q.tests i).path
    ordinary := fun _ => rfl
    anchor_later := hanchor
    anchor_response := fun i => by
      change _ ≤ (Q.family.test i).workingAnchor
      rw [(Q.tests i).anchor]
      exact le_max_left _ _
    start := fun i => (hstart i).trans (Q.tests i).start
    determination := fun i => (heq_of_eq (hdet i)).trans (Q.tests i).determination
    sideDefining := fun i => (hsideDefining i).trans (Q.tests i).sideDefining
    sideWeight := fun i => (hweight i).trans (Q.tests i).sideWeight
    sidePower := fun i => (hpower i).trans (Q.tests i).sidePower
    epsilon := fun i => (hepsilon i).trans (Q.tests i).epsilon
    constant := fun i => (hconstant i).trans (Q.tests i).constant
    good := fun i sign j => (hrooms i sign j).1.trans ((Q.tests i).rooms sign j).2.1
    side := fun i sign j => (hrooms i sign j).2.1.trans ((Q.tests i).rooms sign j).2.2.1
    collarWidth := fun i sign j => (hrooms i sign j).2.2.1.trans ((Q.tests i).rooms sign j).2.2.2.2.1
    domains := by
      intro i sign j z hz
      have hzQ := hdomainQ i sign j hz
      rw [(Q.tests i).domains sign j] at hzQ
      exact hzQ.1
    buffer := fun i => by rw [hbuffer i]; exact le_max_right _ _
    outer := houter
    lower := hlower
    threshold := Q.threshold }
  refine ⟨W, ?_⟩
  intro i sign j z inside past root upper
  change (G i).commonStart < z.re at past
  change z ∈ ((G i).room sign j).domain
  apply hsamples i sign j z
  · rw [(Q.tests i).domains sign j]
    exact ⟨inside, ((Q.tests i).start).symm.trans_lt ((hstart i).symm.trans_lt past)⟩
  · simpa only [(Q.tests i).path] using root
  · simpa only [(Q.tests i).path, (Q.tests i).constant, (Q.tests i).bufferPower,
      (Q.tests i).rooms sign j |>.2.2.1] using upper

/-- Move starts farther, retain the original ordinary tests, and cut the outer
room boundaries. All family constants remain common.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
theorem narrowedResponse_exists (rs : FlagPacketResponse B seed) : Nonempty (NarrowedResponse rs) :=
  let ⟨W, _⟩ := narrowedResponse_exists_retaining_samples rs
  ⟨W⟩

#print axioms narrowedResponse_exists_retaining_samples

end Hilbert16.InversePackets.DatumEstimates.ControlledResponse
