import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Tools.JointLawContextStartRecut
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
import Hilbert16.CleanRoom.Tools.JointLawSourceStartAdvance
import Hilbert16.CleanRoom.Tools.JointLawSourceStartAdvanceData
import Hilbert16.RequestRooms.AngularRooms
/-! # Starting a family at prescribed cuts before the ready columns of a threshold

A family in the angular rooms starts again at prescribed later cuts on the same paths, with its angular parameters, its
Taylor control and its cutoff determinations. When a common far threshold is ready only past these cuts, the restarted
family is a start advance of the original one, so a response of the restarted family is read as a response of the
original one.
Source: `03-separation.tex:91–112,142–147`; `04-calculus.tex:34–77,95–127`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- A family in the angular rooms starts at prescribed later cuts, and is a start advance for every common far threshold
which is ready only past these cuts. Source: `03-separation.tex:91–112,142–147`; `04-calculus.tex:34–77,95–127`. -/
theorem exists_flagStartAdvance {N : ℕ} (A : ControlledPacketTests F b R ι) (angular : A.InAngularRooms)
    (flags : ∀ i, PacketFlagEvaluation C (A.test i)) (taylor : Nonempty (OrdinaryTaylorControl A N))
    (H : RateThreshold m) (numerical : CommonFar A H) (s : ι → ℝ)
    (after : ∀ i, (A.test i).geometry.commonStart ≤ s i)
    (past : ∀ i u, (A.test i).workingAnchor - R.backstep < u → H.Ready (A.test i).path u → s i < u) :
    ∃ (B : ControlledPacketTests F b R ι) (seeds : ∀ i, PacketFlagEvaluation C (B.test i)),
      FlagSourceStartAdvance flags seeds H ∧ B.InAngularRooms ∧ Nonempty (OrdinaryTaylorControl B N) ∧
      B.threshold = A.threshold ∧ (∀ i, (B.test i).geometry.commonStart = s i) ∧
      (∀ i, (B.test i).workingAnchor = s i + R.backstep) ∧ (∀ i, (B.test i).path = (A.test i).path) ∧
      ∀ i, (B.test i).ordinary = (A.test i).ordinary := by
  let a (i : ι) : ℝ := s i + R.backstep
  have later (i : ι) : (A.test i).workingAnchor ≤ a i := by
    have h := after i
    rw [(A.test i).geometry_backstep] at h
    change (A.test i).workingAnchor ≤ s i + R.backstep
    linarith
  obtain ⟨B, seeds, angularB, taylorB, read, same⟩ := contextTests_reanchor_with_cutoffs A angular flags taylor a later
  have cut (i : ι) : (B.family.test i).workingAnchor - R.backstep = s i := by
    rw [(B.tests i).anchor]
    change s i + R.backstep - R.backstep = s i
    ring
  have inputs (i : ι) : (A.test i).SameInputs (B.family.test i) := by
    unfold PacketTest.SameInputs
    rw [(B.tests i).path, (B.tests i).ordinary]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨B.family, seeds, {
    sameInputs := inputs
    inside := read.domains
    sideWeight := fun i => (B.tests i).sideWeight
    sidePower := fun i => (B.tests i).sidePower
    epsilon := fun i j => congrFun (B.tests i).epsilon j
    contours := fun i sign j u _ _ =>
      ⟨congrFun ((B.tests i).rooms sign j).2.1 u, congrFun ((B.tests i).rooms sign j).2.2.1 u⟩
    defining := fun i sign j z _ => by rw [(B.tests i).sideDefining]
    logarithm := read.logarithm
    retainedComparisons := by rw [B.threshold]; exact fun e he => ⟨e, he, rfl⟩
    sourceComparisons := by rw [B.threshold]; exact fun e he => ⟨e, he, rfl⟩
    familyReady := fun i u ready => by
      rw [B.threshold, (B.tests i).path] at ready
      exact ready
    numerical := numerical
    past := fun i u late ready => by rw [cut i]; exact past i u late ready
    cutoffDomain := fun i c => by rw [((same i).2.1 c)]
    cutoffJet := fun i c word => (same i).2.2 c word
    lifts := fun i sign j => congrFun (congrFun (same i).1.1 sign) j },
    angularB, taylorB, B.threshold, fun i => ?_, fun i => (B.tests i).anchor, fun i => (B.tests i).path,
    fun i => (B.tests i).ordinary⟩
  rw [(B.tests i).start]
  change s i + R.backstep - R.backstep = s i
  ring

#print axioms exists_flagStartAdvance

end Hilbert16.CleanRoom.JointGrowth
