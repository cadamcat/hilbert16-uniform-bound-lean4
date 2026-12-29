import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.WindowComparisonNativeGraph
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.PreparedRouteGraphMap
/-! # A selected regular step of the prepared history -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.Stage Hilbert16.LocalElimination

variable {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {A : PacketRegimeWitness (Y 0).core} {P : OrdinaryImplicitProblem Tag F n q b u}
  {S : RealSquarePacketSystem P}
  {oldLater : PacketRequest m (n + q) k (Fin.append b u) → PacketRequest m (n + q) k (Fin.append b u) → Prop}
  {newLater : PacketRequest m n k b → PacketRequest m n k b → Prop}

/-- One regular step fixes its actual branch, simultaneous old-slot
outputs and projected reference clock. Its compared families can be
read at the prepared windows of this graph.
Source: `04-calculus.tex:210–241,663–694,927–1105`; `05-elimination.tex:254–269,319–332`. -/
structure PreparedRegularStep
    (newLater : PacketRequest m n k b → PacketRequest m n k b → Prop) (S : RealSquarePacketSystem P)
    (Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)) (A : PacketRegimeWitness (Y 0).core) where
  room : PacketRealImplicitRoom S
  branch : RealOrdinaryBranch room.problem
  graph : LiftedImplicitGraph S room branch
  comparison : WindowComparisonGraph graph
  cores : Fin (d + 1) → PacketCore graph.Lift F n b
  common : SeparateCommon cores
  prepared : PreparedRawReady newLater (fields cores common)
  pulled : ∀ i, PulledSlot graph (Y i) (cores i)
  calculated : ∀ i, CalculatedScalar graph (Y i) (cores i)
  backgrounds : CalculatedBackgrounds graph (cores 0)
  wide : WideFrame (cores 0)
  cofinal : RoomCofinal (Y 0).core (cores 0)
  clock : ℕ → ℕ
  strict : StrictMono clock
  along : RegimeAt (cores 0) (fun a => eraseGraphState (A.point (clock a)))

namespace PreparedRegularStep

variable (step : PreparedRegularStep newLater S Y A)

def slots : Fin (d + 1) → RealPacketField step.graph.Lift F n b :=
  fields step.cores step.common

def regime : PacketRegimeWitness (step.slots 0).core :=
  step.along.choose

/-- The selected graph sends each new real slot to its original value.
Source: `04-calculus.tex:210–241,943–953,1068–1105`. -/
def scalarMap (i : Fin (d + 1)) : RealPacketMap (Y i) (step.slots i) :=
  (step.pulled i).realPacketMap

end PreparedRegularStep

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
