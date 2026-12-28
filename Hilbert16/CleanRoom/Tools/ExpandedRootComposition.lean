import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.PrimitiveSaturationComposition
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The composite flag on the actual expanded primitive

The primitive test uses a tail of its supplied numerical flag. A
further saturation of the actual tested anchors composes that tail
with both selected clocks and both retained embeddings. Source:
`04-calculus.tex:1107–1137`, `05-elimination.tex:593–605,636–649`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} (source : RootCertificate P A)
  (S : FlagSaturation (packetOrdinaryFlag P.core A)) (free : Fin k ↪o Fin S.freeCount)
  (ok : (retest source S free).isSome)

/-- The selected primitive test's tail is read on both its scale
and its ordinary reference sequences. -/
def testedTailIndex : ℕ := (tested source S free ok).2.2.2.2.2.2.2.choose

theorem tested_tail_scale (a : ℕ) (i : Fin S.scaleCount) :
    (anchors source S free ok).flag.scale a i = S.flag.sequence.scale (a+testedTailIndex source S free ok) i := by
  exact congrFun ((tested source S free ok).2.2.2.2.2.2.2.choose_spec.choose_spec.2.1 a) i

theorem tested_tail_ordinary (a : ℕ) (i : Fin S.ordinaryCount) :
    (anchors source S free ok).point a (Fin.castAdd S.freeCount i) =
      S.flag.ordinary (a+testedTailIndex source S free ok) i := by
  have p := (tested source S free ok).2.2.2.2.2.2.2.choose_spec.choose_spec.1 a
  change (anchors source S free ok).point a = point S (a+testedTailIndex source S free ok) at p
  rw [p,point,Fin.append_left]

variable (W : FlagSaturation (packetOrdinaryFlag (field source S free ok).core (anchors source S free ok)))

/-- The actual further selected saturation, viewed directly as a
saturated extension of the root flag. Its flag sequence is exactly
the further saturation's own sequence. -/
def composeOnTested : FlagSaturation (packetOrdinaryFlag P.core A) :=
  S.composeAlong (fun a => a+testedTailIndex source S free ok)
    (fun _ _ h => Nat.add_lt_add_right h _) (tested_tail_scale source S free ok)
    (tested_tail_ordinary source S free ok) W

theorem composeOnTested_spec :
    (composeOnTested source S free ok W).flag = W.flag ∧
    (composeOnTested source S free ok W).oldNode = S.oldNode.comp W.oldNode ∧
    (composeOnTested source S free ok W).subsequence = clock source S free ok ∘ W.subsequence :=
  ⟨rfl,rfl,rfl⟩

/-- Eligibility of the composite saturation is the numerical condition
for the root presentation to supply its second actual retest. -/
theorem composeOnTested_retest (recorded : RecordedRetests source) (pos : P.Positive) (next : Fin S.freeCount ↪o Fin W.freeCount)
    (eligible : FloorPlan.eligible (composeOnTested source S free ok W) (free.comp next)) :
    (retest source (composeOnTested source S free ok W) (free.comp next)).isSome :=
  retest_of_eligible source _ _ recorded pos eligible

#print axioms composeOnTested
#print axioms composeOnTested_spec
#print axioms composeOnTested_retest

end Hilbert16.CleanRoom.Refinement
