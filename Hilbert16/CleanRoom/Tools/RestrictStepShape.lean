import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Transport
/-! # The shape of a zero section step

An actual zero section is the section move on the history of the chart it
starts from; that chart has the origin as its ordinary base point.
Source: `05-elimination.tex:35–58,723–748,878–941`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The number of a section move is the number of its instruction. -/
theorem Move.section_of_restrict {n' l' : ℕ} {b' : Space n'} {c' : Space l'} (M : Move b' c') {l : ℕ}
    (hi : M.instruction = .restrict l) : n' = l+1 ∧ l' = l := by
  cases M with
  | affine => cases hi
  | passive => cases hi
  | «section» r =>
    cases hi
    exact ⟨rfl,rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- An actual zero section is the section move on the history of its
starting chart. -/
theorem ActualStep.section_shape {U V : Endpoint source} {i : Instruction} (h : ActualStep U V i) {l : ℕ}
    (hi : i = .restrict l) :
    ∃ (TE : Type) (ME KE dE : ℕ) (FE : FlagSignature ME KE)
      (YE : Fin (dE+1) → RealPacketField TE FE (l+1) 0) (BE : PacketRegimeWitness (YE 0).core)
      (HE : StageHistory source YE BE) (okE : ((Move.section l).calculate YE).isSome)
      (SE : RegimeAt ((Move.section l).slots YE okE 0).core ((Move.section l).sample KE BE.point)),
      HE.endpoint = U ∧ (HE.move (Move.section l) okE SE).endpoint = V := by
  cases h with
  | absorb => cases hi
  | move U M ok points =>
    rcases U with ⟨Tag,Mm,Kk,N,d,G,c,Y,B,H⟩
    cases M with
    | affine => cases hi
    | passive => cases hi
    | «section» r =>
      cases hi
      exact ⟨_,_,_,_,_,_,_,H,ok,points,rfl,rfl⟩
  | solve => cases hi
  | adjust => cases hi
  | narrow => cases hi
  | select => cases hi

#print axioms Move.section_of_restrict
#print axioms ActualStep.section_shape

end Hilbert16.CleanRoom
