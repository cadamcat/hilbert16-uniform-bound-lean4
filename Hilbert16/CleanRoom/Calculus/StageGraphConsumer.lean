import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketAtlases.ImplicitGraphPacketAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ImplicitTailAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.GraphPacketSamples
import Hilbert16.CleanRoom.Calculus.GraphTailSlot
import Hilbert16.CleanRoom.Calculus.PulledBackRawsContract
import Hilbert16.CleanRoom.Calculus.SelectedOldOperands
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformDatumLaw
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.GraphAssembly
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # The common inverse graph of a stage -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField Tag₀ F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core}

namespace SelectedOldOperands

/-- The stored operands of a stage are its base formulas in their given order.
Source: `04-calculus.tex:210–241,1068–1105`. -/
def stored (H : StageHistory origin Y B) : SelectedOldOperands H (d + 1) where
  formula := PacketFormula.base
  interpreted := fun _ => rfl

@[simp] theorem stored_field (H : StageHistory origin Y B) (i : Fin (d + 1)) :
    (stored H).field i = Y i := rfl

end SelectedOldOperands

/-- Assemble the stage solution from the stored operands on the prepared graph.
Source: `04-calculus.tex:210–241,943–1105`. -/
theorem Stage.solve_of_calculus (H : StageHistory origin Y B)
    (indices : Fin q → Fin (d + 1)) (reg : Stage.Regular Y indices)
    {room : PacketRealImplicitRoom (Stage.system Y indices H.ready reg)}
    {branch : RealOrdinaryBranch room.problem}
    {graph : LiftedImplicitGraph (Stage.system Y indices H.ready reg) room branch}
    (scalars : PulledBackRawsOn (H := H) graph) :
    (Stage.solve Y indices H.ready reg).isSome := by
  obtain ⟨previous, broadOrder, identify, marking, comparison, all⟩ :=
    scalars
  obtain ⟨_, _, _, _, _, _, _, out, _, _, _, receipts, _⟩ :=
    all (d + 1) (SelectedOldOperands.stored H)
  have slots i := (receipts i).2.1
  exact Stage.solve_of_graphSlots (room := room) (branch := branch) (graph := graph) (out := out)
    (fun i => (receipts i).1.law) (Stage.sharedFrame_of_graphSlots slots) (fun i => (slots i).pulled)
    ⟨previous, broadOrder, identify, marking, comparison⟩

#print axioms SelectedOldOperands.stored_field
#print axioms Stage.solve_of_calculus

end Hilbert16.CleanRoom
