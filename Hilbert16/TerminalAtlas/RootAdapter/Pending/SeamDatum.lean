import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RetestHistories
import Hilbert16.CleanRoom.RetestRooms
import Hilbert16.CleanRoom.RetestSelection
/-! # A datum with identity transitions at the unused nodes

The refined flag asks the primitive assumption anew, and the inserted nodes
contribute identity transitions, on the histories and on the planned replies.
Source: `04-calculus.tex:95–122,1107–1137`, `05-elimination.tex:1038–1051`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {T : Type} {m M N L : ℕ} {F' : FlagSignature M L} {b' : Space N}

/-- The unused transitions of a datum, on its histories and its planned replies.
Source: `04-calculus.tex:1113–1117,1135–1137`. -/
def SeamReplay (node : Fin m ↪o Fin M) {K : PacketCore T F' N b'} (D : PacketData K) : Prop :=
  (∀ h : D.availability.History, Unused node ((D.availability.state h).evaluation ())) ∧
  ∀ R (ι : Type) (A : ControlledPacketTests F' b' (D.plan R).working ι)
    (covers : A.Covers (D.plan R).comparisons) (rooms : D.familyRooms R ι A)
    (seed : ∀ i, PacketFlagEvaluation K (A.test i)) (i : ι),
    Unused node ((D.planned_response R ι A covers rooms seed).evaluation i)

/-- A datum with identity transitions at the unused nodes has the selected
retest at every regime. Source: `04-calculus.tex:46–77,1109–1125`. -/
theorem SeamReplay.selection {node : Fin m ↪o Fin M} {K : PacketCore T F' N b'} {D : PacketData K}
    (seams : SeamReplay node D) (B : PacketRegimeWitness K) : RetestSelection node B D :=
  ⟨RetestAnchorFamily.ofRegime D B,fun h _ => seams.1 h,seams.2⟩

#print axioms SeamReplay.selection

end Hilbert16.CleanRoom.Refinement
