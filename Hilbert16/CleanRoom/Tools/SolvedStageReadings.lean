import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Transport
/-! # Readings of a solved stage on an abstract history

The path, the clock and the slot count of a solved stage are read once
here, for an abstract previous history. Identifying them in place for two
concrete solved stages unfolds the selected solution of the square system. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {TY : Type} {M K N d l : ℕ} {G : FlagSignature M K} {c : Space N} {r : Space l}
  {Y : Fin (d+1) → RealPacketField TY G (N+l) (Fin.append c r)}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)
  (idx : Fin l → Fin (d+1)) (reg : Stage.Regular Y idx)
  (ok : (Stage.solveWithRaws Y B idx H.ready reg).isSome) (s : ℕ → ℕ) (strict : StrictMono s)
  (along : RegimeAt (((Stage.solveWithRaws Y B idx H.ready reg).get ok).scalar 0).core
    (fun a => eraseGraphState (B.point (s a))))

/-- The path of a solved stage appends the solve to the previous path. -/
theorem implicit_endpoint_path :
    (H.implicit idx reg ok s strict along).endpoint.path =
      Position.append H.endpoint H.endpoint.path (.solve c r idx)
        ((Stage.solveWithRaws Y B idx H.ready reg).get ok).input s := by
  simp only [Endpoint.path, StageHistory.endpoint, StageHistory.path, StageHistory.implicit,
    StageChain.path]
  rfl

/-- The clock of a solved stage reads the previous clock along the chosen
subsequence. -/
theorem implicit_endpoint_index :
    (H.implicit idx reg ok s strict along).endpoint.index = H.endpoint.index ∘ s := by
  funext a
  simp only [Endpoint.index, StageHistory.endpoint, StageHistory.index, StageHistory.implicit,
    StageChain.index, StageChain.placement, Function.comp_apply]

/-- A solved stage keeps the slot count. -/
theorem implicit_endpoint_d : H.endpoint.d = (H.implicit idx reg ok s strict along).endpoint.d := by
  simp only [StageHistory.endpoint]

#print axioms implicit_endpoint_path
#print axioms implicit_endpoint_index
#print axioms implicit_endpoint_d

end Hilbert16.CleanRoom.StageHistory
