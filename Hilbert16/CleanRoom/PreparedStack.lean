import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Transport
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The prepared initial scalar determines the same chains of charts -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M K l d : ℕ} {G : FlagSignature M K} {c : Space l}
  {Y : Fin (d+1) → RealPacketField Tag G l c} {B : PacketRegimeWitness (Y 0).core}

/-- The initial scalar is prepared only once. The same operations
and the same retained subsequences are valid from that scalar.
Source: `04-calculus.tex:223–241`, `05-elimination.tex:48–58,653–673`. -/
def StageChain.prepared {free : Fin k ↪o Fin K} (H : StageChain source free Y B) :
    StageChain source.prepared free Y B := by
  induction H with
  | start O eq =>
    cases O with
    | initial pos record => exact .start (.initial pos record) eq
    | expanded pos S retained keeps ok =>
      exact .start (.expanded (source := source.prepared) pos S retained keeps ok) eq
  | absorb _ ready f adm ok pos can ih => exact .absorb ih ready f adm ok pos can
  | move _ M ok e ih => exact .move ih M ok e
  | implicit _ idx ready reg ok seq strict along ih =>
    exact .implicit ih idx ready reg ok seq strict along
  | adjust _ shift small fixed ok ih => exact .adjust ih shift small fixed ok
  | narrow _ U W h e ih => exact .narrow ih U W h e
  | subsequence _ f hf ih => exact .subsequence ih f hf

def StageHistory.preparedStack (H : StageHistory source Y B) : RawStack source.prepared Y B :=
  .start ⟨H.oldFree,H.chain.prepared⟩

#print axioms StageChain.prepared
#print axioms StageHistory.preparedStack

end Hilbert16.CleanRoom
