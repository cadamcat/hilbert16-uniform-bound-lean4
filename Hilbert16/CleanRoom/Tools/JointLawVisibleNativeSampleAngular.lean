import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteTrialAccess
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation
import Hilbert16.CleanRoom.Tools.JointLawAdmittedNativeSampleCut
import Hilbert16.CleanRoom.Tools.JointLawContextAngularCut
import Hilbert16.CleanRoom.Tools.JointLawSourceRoomReadback
import Hilbert16.CleanRoom.Tools.JointLawSourceStartAdvance
import Hilbert16.CleanRoom.Tools.JointLawVisibleNativeSampleSource
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
/-! # Angular admission of the visible native sample family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open private alignedInputEvaluation alignedInputEvaluation_lift alignedInputEvaluation_jet from Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : RoomComplexPathSupply C D}
  {q W : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b W ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
  {S : AdmittedNativeSampleCutReply V q A seed}

/-- The common angular parameters of the visible seed still admit the
buffered family cut from the actual native rooms. This second
restriction keeps the native start and leaves the native sample
evaluation unchanged.
Source: 02-flags.tex:581–630; 03-separation.tex:91–112,142–172;
04-calculus.tex:34–77,95–109,695–713. -/
theorem VisibleNativeSampleSource.inAngularRooms (B : VisibleNativeSampleSource S)
    (angular : A.InAngularRooms) :
    ∃ B' : VisibleNativeSampleSource S, B'.family.InAngularRooms := by
  obtain ⟨p, paid, inRoom⟩ := angular
  obtain ⟨L, G, room, kept, restrict, Taylor, _, _, ordinary⟩ :=
    contextTests_cutAngularRooms_at_member_parameters_with_ordinary B.family B.flags
  have angles : L.InAngularRooms := by
    refine ⟨p, paid, fun i => ?_⟩
    have common : (⟨(B.family.test i).geometry.sideWeight, (B.family.test i).geometry.epsilon⟩ :
        AngularParameters m) = p := by
      cases p
      congr
      · exact (B.sideWeight i).trans (inRoom i).2.1
      · exact (B.angles i).trans (funext (inRoom i).1)
    exact common ▸ room i
  let input (i : ι) : (A.test i).input = (L.test i).input := by
    have source : (A.test i).SameInputs (B.family.test i) := by
      unfold PacketTest.SameInputs
      rw [B.path i, B.ordinary i]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact funext fun z => (source.input_eq z).trans ((restrict.sameInputs i).input_eq z)
  let flags (i : ι) : PacketFlagEvaluation C (L.test i) :=
    { G i with
      cutoffDomain := (seed i).cutoffDomain
      cutoff := fun c => alignedInputEvaluation (input i) ((seed i).cutoff c) Set.Subset.rfl }
  exact ⟨{
    family := L
    flags := flags
    path := fun i => (restrict.path i).trans (B.path i)
    ordinary := fun i => (ordinary i).trans (B.ordinary i)
    threshold := restrict.comparisons.trans B.threshold
    taylor := fun N old => Taylor N (B.taylor N old).some
    starts := fun i => (kept i).2.2.1.trans (B.starts i)
    anchors := fun i => (B.anchors i).trans_eq (restrict.anchor i).symm
    inside := fun i sign j => (restrict.inside i sign j).trans (B.inside i sign j)
    angles := fun i => (kept i).2.2.2.2.1.trans (B.angles i)
    sideWeight := fun i => (restrict.sideWeight i).trans (B.sideWeight i)
    sidePower := fun i => (restrict.sidePower i).trans (B.sidePower i)
    contours := fun i sign j => ⟨(restrict.good i sign j).trans (B.contours i sign j).1,
      (restrict.side i sign j).trans (B.contours i sign j).2⟩
    defining := fun i sign j z present => by
      rw [restrict.defining i]
      exact B.defining i sign j z (restrict.inside i sign j present)
    marks := fun i sign j => (congrFun (congrFun (restrict.lifts i) sign) j).trans (B.marks i sign j)
    cutoffDomain := fun _ _ => rfl
    cutoffLift := fun i c => alignedInputEvaluation_lift (input i) ((seed i).cutoff c) Set.Subset.rfl
    cutoffJets := fun i c word =>
      congrFun (alignedInputEvaluation_jet (input i) ((seed i).cutoff c) Set.Subset.rfl) word }, angles⟩

#print axioms VisibleNativeSampleSource.inAngularRooms

end Hilbert16.CleanRoom.JointGrowth
