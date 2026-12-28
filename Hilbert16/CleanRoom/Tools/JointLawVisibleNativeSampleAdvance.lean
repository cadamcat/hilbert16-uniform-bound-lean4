import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteTrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawAdmittedNativeSampleCut
import Hilbert16.CleanRoom.Tools.JointLawRetunedSampleDeterminations
import Hilbert16.CleanRoom.Tools.JointLawSourceStartAdvance
import Hilbert16.CleanRoom.Tools.JointLawSourceStartAdvanceData
import Hilbert16.CleanRoom.Tools.JointLawVisibleNativeSampleSource
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The original seed window of a shorter native sample response -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : RoomComplexPathSupply C D}
  {q W : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b W ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
  {S : AdmittedNativeSampleCutReply V q A seed}

/-- The restored visible family reads the original seed on the time
window paid by the native response. The root ray gives the new start
for every numerical column of that window. Source:
03-separation.tex:91–112,142–172; 04-calculus.tex:34–77,95–109,695–713. -/
theorem VisibleNativeSampleSource.advance (B : VisibleNativeSampleSource S) :
    FlagSourceStartAdvance seed B.flags S.guard := by
  have inside (i : ι) (sign : Bool) (j : Fin m) :
      ((B.family.test i).geometry.room sign j).domain ⊆ ((A.test i).geometry.room sign j).domain :=
    (B.inside i sign j).trans (S.inside i sign j)
  have read (i : ι) : (A.test i).SameInputs (B.family.test i) := by
    unfold PacketTest.SameInputs
    rw [B.path i, B.ordinary i]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine {
    sameInputs := read
    inside := inside
    sideWeight := B.sideWeight
    sidePower := B.sidePower
    epsilon := fun i j => congrFun (B.angles i) j
    contours := ?_
    defining := B.defining
    logarithm := ?_
    retainedComparisons := by rw [B.threshold]; exact fun e he => ⟨e, he, rfl⟩
    sourceComparisons := by rw [B.threshold]; exact fun e he => ⟨e, he, rfl⟩
    familyReady := by intro i u; rw [B.threshold, B.path i]; exact id
    numerical := S.numerical
    past := ?_
    cutoffDomain := fun i c => (B.cutoffDomain i c).symm ▸ Set.Subset.rfl
    cutoffJet := B.cutoffJets
    lifts := B.marks }
  · intro i sign j u past _
    have native : (S.family.test i).geometry.commonStart < u := by
      rwa [(B.family.test i).geometry.common_start, B.starts i] at past
    exact ⟨(congrFun (B.contours i sign j).1 u).trans (S.contours i sign j u native).1,
      (congrFun (B.contours i sign j).2 u).trans (S.contours i sign j u native).2⟩
  · intro i sign j z present
    have readInput : (B.family.test i).input z = (A.test i).input z := ((read i).input_eq z).symm
    exact ((B.flags i).determinations_at_equal_input (seed i) sign j (B.marks i sign j)
      readInput present (inside i sign j present)).1 j
  · intro i u past ready
    have now := (S.ray i u past ready true).1
    rw [(S.family.test i).geometry.common_start, Complex.ofReal_re, ← B.starts i,
      (B.family.test i).geometry_backstep] at now
    exact now

#print axioms VisibleNativeSampleSource.advance

end Hilbert16.CleanRoom.JointGrowth
