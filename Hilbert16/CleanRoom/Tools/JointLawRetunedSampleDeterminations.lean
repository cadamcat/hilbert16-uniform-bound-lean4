import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawAdmittedNativeSampleCut
import Hilbert16.CleanRoom.Tools.JointLawReplyJets
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Common determinations on the retuned native sample rooms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b}
  {A : PacketTest F n b R} {B : PacketTest F n b W}

/-- The retained band mark fixes the logarithms and backgrounds at a
common independent input in both rooms. This applies when the tests
used different numerical tuning for the same free functions.
Source: 03-separation.tex:106–109; 04-calculus.tex:90–109,141–158. -/
theorem PacketFlagEvaluation.determinations_at_equal_input
    (E : PacketFlagEvaluation C A) (V : PacketFlagEvaluation C B)
    (sign : Bool) (j : Fin m) (mark : E.lift sign j = V.lift sign j) {z : ℂ}
    (input : A.input z = B.input z)
    (present : z ∈ (A.geometry.room sign j).domain) (native : z ∈ (B.geometry.room sign j).domain) :
    (∀ l, (A.geometry.determination sign j).logarithm l z =
      (B.geometry.determination sign j).logarithm l z) ∧
    (A.geometry.determination sign j).background z = (B.geometry.determination sign j).background z := by
  constructor
  · intro l
    have same := (E.logarithm_lift sign j l).trans (mark.trans (V.logarithm_lift sign j l).symm)
    have jet := (E.logarithm sign j l).sameSourceJetAt (V.logarithm sign j l) same input present native []
    exact (E.logarithm_identity sign j l z present).symm.trans (jet.trans (V.logarithm_identity sign j l z native))
  · funext l
    have same := (E.background_lift sign j l).trans (mark.trans (V.background_lift sign j l).symm)
    have jet := (E.background sign j l).sameSourceJetAt (V.background sign j l) same input present native []
    exact (E.background_identity sign j l z present).symm.trans (jet.trans (V.background_identity sign j l z native))

#print axioms PacketFlagEvaluation.determinations_at_equal_input

end Hilbert16.Blueprint

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : RoomComplexPathSupply C D}
  {q W : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b W ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}

/-- Every point of the native room has the visible independent input
and the visible determination at its retained band mark.
Source: 03-separation.tex:106–109,142–172; 04-calculus.tex:90–109,141–158,695–713. -/
theorem AdmittedNativeSampleCutReply.determinations (S : AdmittedNativeSampleCutReply V q A seed)
    (i : ι) (sign : Bool) (j : Fin m) {z : ℂ} (native : z ∈ ((S.family.test i).geometry.room sign j).domain) :
    (∀ l, ((S.family.test i).geometry.determination sign j).logarithm l z =
      ((A.test i).geometry.determination sign j).logarithm l z) ∧
    ((S.family.test i).geometry.determination sign j).background z =
      ((A.test i).geometry.determination sign j).background z := by
  have input : (S.family.test i).input z = (A.test i).input z := by
    unfold PacketTest.input
    rw [S.free i, S.ordinary i]
  exact ((S.evaluation i).flag).determinations_at_equal_input (seed i)
    sign j (S.marks i sign j) input native (S.inside i sign j native)

#print axioms AdmittedNativeSampleCutReply.determinations

end Hilbert16.CleanRoom.JointGrowth
