import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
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
import Hilbert16.CleanRoom.Calculus.FittedListedMemberData
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.PreparedRouteEvaluatedSolves
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaState
import Hilbert16.CleanRoom.Calculus.PreparedRouteListedOn
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.PreparedRouteRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteRegularStep
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedList
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowComparisonNativeGraph
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Transport
import Hilbert16.FlagPaths.Blocks
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
/-! # The prepared regular step on its selected graph -/

set_option autoImplicit false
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

/-- The selected graph and stored payload yield the positive successor.
The evaluated libraries continue to use that graph and its selected
service. Source: `04-calculus.tex:210–241,943–953,1068–1105`. -/
theorem exists_preparedRegularStep_on_selectedGraph
    {room : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch room.problem}
    (graph : LiftedImplicitGraph S room branch) (comparison : WindowComparisonGraph graph)
    (service : PreparedEvaluationService oldLater Y A) (positive : ∀ i, (Y i).Positive)
    (stored : PreparedStoredOn newLater graph Y)
    (libraries : ∀ w (gs : Fin w → PacketFormula (d + 1) (n + q) m k)
      (valid : ∀ i, Stage.wellFormed Y A (gs i)),
        PreparedRawLibrary newLater graph (service.evaluate w gs valid).evaluation.fields) :
    ∃ step : PreparedRegularStep newLater S Y A,
      ∀ w (gs : Fin w → PacketFormula (d + 1) (n + q) m k)
        (valid : ∀ i, Stage.wellFormed Y A (gs i)),
          PreparedRawLibrary newLater step.graph (service.evaluate w gs valid).evaluation.fields := by
  obtain ⟨cores, common, _, prepared, pulled, arrays, backgrounds, wide, cofinal, clock, strict, along⟩ :=
    stored.realized (A := A) positive
  exact ⟨⟨room, branch, graph, comparison, cores, common, prepared, pulled, arrays,
    backgrounds, wide, cofinal, clock, strict, along⟩, libraries⟩

/-- The literal square of the stored fields uses their original equation
indices on the actual evaluated product.
Source: `04-calculus.tex:210–241,623–652,1068–1087`. -/
theorem exists_evaluatedMemberOperands_atSystem {fs : Fin s → PacketFormula (d + 1) (n + q) m k}
    (evaluation : PreparedEvaluation oldLater Y A fs)
    (indices : Fin q → Fin (d + 1)) (ready : Stage.SolverReady Y) (regular : Stage.Regular Y indices) :
    CarriesEquations (Stage.problem Y indices ready regular) evaluation.fields ∧
    CarriesContext (Stage.system Y indices ready regular) evaluation.fields ∧
    ∃ (eqs : Fin q → Fin (d + 1 + s)) (ctx : Fin (d + 1 + s))
      (D : ProductRoom (Stage.system Y indices ready regular).context),
      (∀ r, (evaluation.fields (eqs r)).core.toPacketAtlas =
        ((Stage.problem Y indices ready regular).equation r).toPacketAtlas) ∧
      (evaluation.fields ctx).core = D.core := by
  have equations : CarriesEquations (Stage.problem Y indices ready regular) evaluation.fields := fun r =>
    ⟨Fin.castAdd s (indices r), evaluation.stored_core (indices r)⟩
  have carried : CarriesContext (Stage.system Y indices ready regular) evaluation.fields :=
    ⟨Fin.castAdd s 0, evaluation.stored_core 0⟩
  have inhabited (i : Fin (d + 1 + s)) : ((evaluation.fields i).core.realDomain).Nonempty := by
    rw [evaluation.ready.2.2.2 i, PreparedEvaluation.fields, evaluation.slot_zero]
    exact ⟨evaluation.state.regime.point 0, evaluation.state.regime.admissible 0⟩
  exact ⟨equations, carried, exists_listedMemberOperands equations carried inhabited⟩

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

/-- The stored occurrences give the ordinary service and the zero-prefix
pruning of the actual equations.
Source: `04-calculus.tex:42–77,199–241,494–537,663–694`. -/
theorem PreparedListedOn.squareReceipts {V : ServedChart S.context}
    {near : ℕ → Set (ComplexSpace (n + q))} {order : ℕ}
    {cores : Fin d → PacketCore Tag F (n + q) (Fin.append b u)}
    (listed : PreparedListedOn oldLater V near order cores)
    (indices : Fin q → Fin d) (eq : ∀ e, (S.tuple.core e) = cores (indices e)) :
    PreparedRoomServices V near ∧ ∀ e, ZeroPrefixPruned (S.tuple.core e) := by
  obtain ⟨_, _, index, same, _, law⟩ := listed
  refine ⟨law.service, fun e => ?_⟩
  rw [eq e, ← same (indices e)]
  exact law.zero_pruned (index (indices e))

#print axioms exists_preparedRegularStep_on_selectedGraph
#print axioms exists_evaluatedMemberOperands_atSystem
#print axioms exists_centralMemberCoordinates
#print axioms PreparedListedOn.squareReceipts

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
