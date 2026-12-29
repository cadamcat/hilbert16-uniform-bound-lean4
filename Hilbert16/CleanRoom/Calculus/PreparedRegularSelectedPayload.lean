import Hilbert16.Blueprint.Controls
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Calculus.FittedListedMemberData
import Hilbert16.CleanRoom.Calculus.PreparedRouteRegularStep
/-! # The prepared regular step on its selected graph -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.PacketFormula Hilbert16.LocalElimination Hilbert16.CleanRoom.Stage
open Hilbert16.CleanRoom.Series
open Hilbert16.OrdinaryPacketPackages (ProductRoom)

variable {Tag : Type} {m n k q d s : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {A : PacketRegimeWitness (Y 0).core} {P : OrdinaryImplicitProblem Tag F n q b u}
  {S : RealSquarePacketSystem P}
  {oldLater : PacketRequest m (n + q) k (Fin.append b u) → PacketRequest m (n + q) k (Fin.append b u) → Prop}
  {newLater : PacketRequest m n k b → PacketRequest m n k b → Prop}

/-- The last node of the flag supplies a free direction for the central
atoms of the selected graph. -/
theorem exists_centralMemberCoordinates {W : WideChart S.context} {X : WideSquare S W}
    {L : OrdinaryImplicitLimit P} {weight : ℝ} (G : SheetGraph X L weight) :
    ∃ (tag : G.graph.Lift) (_ : Fin (n + k)), tag = (G.tag, none) := by
  have bands : 0 < m := (Nat.zero_le _).trans_lt S.context.firstBand.isLt
  let last : Fin m := ⟨m - 1, by omega⟩
  obtain ⟨j, _⟩ := Hilbert16.FlagPaths.last_mem_range (F := F)
    (i := last) (show last.val + 1 = m by dsimp [last]; omega)
  exact ⟨(G.tag, none), Fin.natAdd n j, rfl⟩

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
