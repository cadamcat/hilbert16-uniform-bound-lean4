import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.CalculatedArrays
import Hilbert16.CleanRoom.Calculus.PreparedRouteEvaluatedSolves
import Hilbert16.CleanRoom.Calculus.PreparedRouteExactSolve
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRouteGraphMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.PreparedRouteRealized
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WindowComparisonNativeGraph
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Transport
/-! # A selected regular step of the prepared history -/

set_option autoImplicit false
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

theorem regime_point (a : ℕ) :
    step.regime.point a = eraseGraphState (A.point (step.clock a)) :=
  congrFun step.along.choose_spec a

theorem ready : SolverReady step.slots :=
  solverReady_fields _ _

/-- The selected graph sends each new real slot to its original value.
Source: `04-calculus.tex:210–241,943–953,1068–1105`. -/
def scalarMap (i : Fin (d + 1)) : RealPacketMap (Y i) (step.slots i) :=
  (step.pulled i).realPacketMap

end PreparedRegularStep

/-- Both the positive successor and the raw expression libraries use the
same graph. The original slot and every successful evaluated list keep
their own prepared records on the graph.
Source: `04-calculus.tex:210–241,943–953,1068–1105`. -/
theorem exists_preparedRegularStep (context : S.context = (Y 0).core)
    (indices : Fin q → Fin (d + 1)) (equation : ∀ i, (Y (indices i)).core = P.equation i)
    (positive : ∀ i, (Y i).Positive) (service : PreparedEvaluationService oldLater Y A)
    (solves : SolvesPreparedCuts oldLater newLater S) :
    ∃ step : PreparedRegularStep newLater S Y A,
      ∀ s (fs : Fin s → PacketFormula (d + 1) (n + q) m k) (valid : ∀ i, Stage.wellFormed Y A (fs i)),
        PreparedRawLibrary newLater step.graph (service.evaluate s fs valid).evaluation.fields := by
  obtain ⟨room, branch, graph, comparison, stored, libraries⟩ :=
    exists_preparedSolve_on_selectedEvaluations context indices equation service solves
  obtain ⟨cores, common, _, prepared, pulled, arrays, backgrounds, wide, cofinal, clock, strict, along⟩ :=
    stored.realized (A := A) positive
  exact ⟨⟨room, branch, graph, comparison, cores, common, prepared, pulled, arrays,
    backgrounds, wide, cofinal, clock, strict, along⟩, libraries⟩

/-- The suffix through the actual old zeros uses the same independent
input map as the selected regular step.
Source: `04-calculus.tex:675–687,943–953`; `05-elimination.tex:256–262,319–332`. -/
theorem PreparedRegularStep.exists_exactMap {idx : Fin q → Fin (d + 1)}
    {ready : Stage.SolverReady Y} {reg : Stage.Regular Y idx}
    (step : PreparedRegularStep newLater (Stage.system Y idx ready reg) Y A)
    (zero : ∀ᶠ a in atTop, ∀ i, (Y (idx i)).value (A.point a) = 0) :
    ∃ M : AnchoredPacketMap (Y 0) A (step.slots 0),
      M.toRealPacketMap = step.scalarMap 0 ∧
      ∀ a, M.anchors.point a = eraseGraphState (A.point (M.subsequence a)) :=
  (step.pulled 0).exists_exactMap A step.clock step.strict step.along zero

#print axioms exists_preparedRegularStep
#print axioms PreparedRegularStep.scalarMap
#print axioms PreparedRegularStep.exists_exactMap

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
