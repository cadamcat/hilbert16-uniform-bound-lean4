import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation
import Hilbert16.CleanRoom.Calculus.SharedRoomTests
import Hilbert16.CleanRoom.Tools.JointLawAdmittedNativeSampleCut
import Hilbert16.CleanRoom.Tools.JointLawResponseGeometryOrder
import Hilbert16.CleanRoom.Tools.JointLawRetunedFreeRules
import Hilbert16.CleanRoom.Tools.JointLawRetunedSampleDeterminations
import Hilbert16.CleanRoom.Tools.JointLawSampleGeometryOnOriginalPath
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Visible high-order tests for a shorter native sample response -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open private geometry_value alignedInputEvaluation alignedInputEvaluation_lift alignedInputEvaluation_jet from Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : RoomComplexPathSupply C D}
  {q W : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b W ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}

/-- The visible family retains the original independent test data and
the actual native start. Any later sample in its rooms can be sent to
the literal admitted native family at the shorter working backstep.
Source: 03-separation.tex:91–112,142–172; 04-calculus.tex:46–77,95–109,695–713. -/
structure VisibleNativeSampleSource (S : AdmittedNativeSampleCutReply V q A seed) where
  family : ControlledPacketTests F b W ι
  flags : ∀ i, PacketFlagEvaluation C (family.test i)
  path : ∀ i, (family.test i).path = (A.test i).path
  ordinary : ∀ i, (family.test i).ordinary = (A.test i).ordinary
  threshold : family.threshold = A.threshold
  taylor : ∀ N, OrdinaryTaylorControl A N → Nonempty (OrdinaryTaylorControl family N)
  starts : ∀ i, (family.test i).geometry.commonStart = (S.family.test i).geometry.commonStart
  anchors : ∀ i, (S.family.test i).workingAnchor ≤ (family.test i).workingAnchor
  inside : ∀ i sign j, ((family.test i).geometry.room sign j).domain ⊆ ((S.family.test i).geometry.room sign j).domain
  angles : ∀ i, (family.test i).geometry.epsilon = (A.test i).geometry.epsilon
  sideWeight : ∀ i, (family.test i).geometry.sideWeight = (A.test i).geometry.sideWeight
  sidePower : ∀ i, (family.test i).geometry.sidePower = (A.test i).geometry.sidePower
  contours : ∀ i sign j,
    ((family.test i).geometry.room sign j).good = ((S.family.test i).geometry.room sign j).good ∧
    ((family.test i).geometry.room sign j).side = ((S.family.test i).geometry.room sign j).side
  defining : ∀ i sign j z, z ∈ ((family.test i).geometry.room sign j).domain →
    (family.test i).geometry.sideDefining sign j z = (A.test i).geometry.sideDefining sign j z
  marks : ∀ i sign j, (flags i).lift sign j = (seed i).lift sign j
  cutoffDomain : ∀ i c, (flags i).cutoffDomain c = (seed i).cutoffDomain c
  cutoffLift : ∀ i c, ((flags i).cutoff c).lift = ((seed i).cutoff c).lift
  cutoffJets : ∀ i c word, ((flags i).cutoff c).jet word = ((seed i).cutoff c).jet word

set_option maxHeartbeats 1300000 in
/-- Place the returned native rooms on the original path and reinstate
the visible Taylor order. The native working anchors precede those of
the resulting visible tests. The original seed cutoffs are read on
the same independent input.
Source: 02-flags.tex:288–305,581–630,793–834;
03-separation.tex:91–112,142–172,1092–1103; 04-calculus.tex:46–77,95–109,695–713. -/
theorem AdmittedNativeSampleCutReply.visibleSource (S : AdmittedNativeSampleCutReply V q A seed)
    (shorter : (D.plan q).working.backstep ≤ W.backstep) :
    Nonempty (VisibleNativeSampleSource S) := by
  let delay := W.backstep - (D.plan q).working.backstep
  let factor := 1 + delay / min 1 (Real.log 2)
  have factor_pos : 0 ≤ factor := by
    have d : 0 < min 1 (Real.log 2) := lt_min one_pos (Real.log_pos (by norm_num))
    exact add_nonneg zero_le_one (div_nonneg (sub_nonneg.mpr shorter) d.le)
  let restored (i : ι) :=
    (S.family.test i).geometry.exists_onOriginalSamplePath (S.free i).symm (S.referenceLog i).symm
      (((A.test i).geometry.path_start).trans (S.start i))
      (fun sign j => (S.inside i sign j).trans ((A.test i).geometry.path_domain sign j))
      (S.temporary i).choose (S.temporary i).choose_spec.1 delay
      (S.temporary i).choose_spec.2.1 (S.temporary i).choose_spec.2.2
  choose H definingH factorH startH weightH powerH angleH errorH orderH logPowerH bufferH chartH using restored
  let M := max A.commonBound (factor * S.family.commonBound)
  have withinH (i : ι) (sign : Bool) (j : Fin m) :
      ((H i).room sign j).domain ⊆ ((A.test i).geometry.room sign j).domain :=
    (chartH i sign j).1.trans (S.inside i sign j)
  have laterH (i : ι) : (A.test i).geometry.commonStart ≤ (H i).commonStart :=
    (S.start i).trans_eq (startH i).symm
  have largeH (i : ι) : (H i).constant ≤ M :=
    (factorH i).trans_le ((mul_le_mul_of_nonneg_left (S.family.geometry_bound i) factor_pos).trans (le_max_right _ _))
  let G (i : ι) : AngularGeometry (A.test i).path :=
    AngularGeometry.withSourceOrder (A.test i).geometry (H i) rfl rfl (laterH i) (withinH i)
      M ((A.geometry_bound i).trans (le_max_left _ _)) (largeH i)
  have oldScale (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) (present : z ∈ ((G i).room sign j).domain) :
      ((G i).determination sign j).scale j z = ((A.test i).geometry.determination sign j).scale j z := by
    change ((H i).determination sign j).scale j z = _
    unfold BandDetermination.scale
    rw [(chartH i sign j).2.1, (S.determinations i sign j ((chartH i sign j).1 present)).1 j]
  have oldBackground (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
      (present : z ∈ ((G i).room sign j).domain) :
      ((G i).determination sign j).background z = ((A.test i).geometry.determination sign j).background z := by
    change ((H i).determination sign j).background z = _
    rw [(chartH i sign j).2.2.1]
    exact (S.determinations i sign j ((chartH i sign j).1 present)).2
  obtain ⟨B, tests, threshold, _, Taylor⟩ :=
    Hilbert16.CleanRoom.ControlledPacketTests.onSubgeometry_at_same_input_values A G laterH withinH
      oldScale oldBackground
      (fun i => (A.test i).side_weight_guard.trans_eq ((weightH i).trans (S.sideWeight i)).symm)
      (fun i => (angleH i).trans (S.angles i)) (fun _ => rfl) S.family.geometry_error
      (fun i u past => by
        change (H i).error.value u ≤ S.family.geometry_error.value u
        rw [errorH i]
        exact S.family.geometry_error_bound i u ((S.family.test i).geometry_backstep ▸ (startH i ▸ past)))
      (fun _ => rfl) (factor * S.family.commonBound) (fun _ => le_rfl) S.family.bufferBound
      (fun i => (bufferH i).trans_le (S.family.buffer_bound i))
  have read (i : ι) {U : Type} (f : ∀ {P : FreePath F}, AngularGeometry P → U) :
      f (B.test i).geometry = f (G i) := geometry_value (tests i).1 (tests i).2.2.1 f
  have starts (i : ι) : (B.test i).geometry.commonStart = (S.family.test i).geometry.commonStart :=
    (read i (fun g => g.commonStart)).trans (startH i)
  have anchors (i : ι) : (S.family.test i).workingAnchor ≤ (B.test i).workingAnchor := by
    have cut := starts i
    rw [(S.family.test i).geometry_backstep, (B.test i).geometry_backstep] at cut
    linarith only [cut, shorter]
  have inside (i : ι) (sign : Bool) (j : Fin m) :
      ((B.test i).geometry.room sign j).domain ⊆ ((S.family.test i).geometry.room sign j).domain :=
    (read i (fun g => (g.room sign j).domain)).symm ▸ (chartH i sign j).1
  let originalInput (i : ι) : (A.test i).input = (B.test i).input := by
    funext z
    unfold PacketTest.input
    rw [(tests i).1, (tests i).2.1]
  let nativeInput (i : ι) : (S.family.test i).input = (B.test i).input := by
    rw [← originalInput i]
    funext z
    unfold PacketTest.input
    rw [S.free i, S.ordinary i]
  let flags (i : ι) : PacketFlagEvaluation C (B.test i) :=
    { Hilbert16.CleanRoom.PacketFlagEvaluation.onRetainedSubrooms (S.evaluation i).flag (nativeInput i)
        (inside i)
        (fun sign j l z => by
          rw [read i (fun g => (g.determination sign j).background z l)]
          change _ = ((H i).determination sign j).background z l
          rw [(chartH i sign j).2.2.1])
        (fun sign j l z => by
          rw [read i (fun g => (g.determination sign j).logarithm l z)]
          change _ = ((H i).determination sign j).logarithm l z
          rw [(chartH i sign j).2.1]) with
      cutoffDomain := (seed i).cutoffDomain
      cutoff := fun c => alignedInputEvaluation (originalInput i) ((seed i).cutoff c) Set.Subset.rfl }
  exact ⟨{
    family := B
    flags := flags
    path := fun i => (tests i).1
    ordinary := fun i => (tests i).2.1
    threshold := threshold
    taylor := Taylor
    starts := starts
    anchors := anchors
    inside := inside
    angles := fun i => (read i (fun g => g.epsilon)).trans ((angleH i).trans (S.angles i))
    sideWeight := fun i => (read i (fun g => g.sideWeight)).trans ((weightH i).trans (S.sideWeight i))
    sidePower := fun i => (read i (fun g => g.sidePower)).trans ((powerH i).trans (S.sidePower i))
    contours := fun i sign j =>
      ⟨(read i (fun g => (g.room sign j).good)).trans (chartH i sign j).2.2.2.2.1,
        (read i (fun g => (g.room sign j).side)).trans (chartH i sign j).2.2.2.2.2.1⟩
    defining := fun i sign j z present => by
      rw [read i (fun g => g.sideDefining sign j z)]
      change (H i).sideDefining sign j z = _
      rw [definingH i]
      exact S.defining i sign j z (inside i sign j present)
    marks := S.marks
    cutoffDomain := fun _ _ => rfl
    cutoffLift := fun i c => alignedInputEvaluation_lift (originalInput i) ((seed i).cutoff c) Set.Subset.rfl
    cutoffJets := fun i c word =>
      congrFun (alignedInputEvaluation_jet (originalInput i) ((seed i).cutoff c) Set.Subset.rfl) word }⟩

#print axioms AdmittedNativeSampleCutReply.visibleSource

end Hilbert16.CleanRoom.JointGrowth
