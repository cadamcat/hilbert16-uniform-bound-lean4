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
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.PreparedRouteEvaluatedSolves
import Hilbert16.CleanRoom.Calculus.PreparedRouteExactSolve
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.GraphAssembly
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RegimeGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Transport
import Hilbert16.LocalElimination.TestLaws
/-! # The next prepared products of a regular solve -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.Stage Hilbert16.LocalElimination
open scoped Topology

variable {Tag : Type} {m n k q d s : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {A : PacketRegimeWitness (Y 0).core} {P : OrdinaryImplicitProblem Tag F n q b u}
  {S : RealSquarePacketSystem P}
  {oldLater : PacketRequest m (n + q) k (Fin.append b u) → PacketRequest m (n + q) k (Fin.append b u) → Prop}
  {newLater : PacketRequest m n k b → PacketRequest m n k b → Prop}
  {R : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch R.problem} {graph : LiftedImplicitGraph S R branch}

private theorem cast_regime_point {K L : PacketCore Tag F (n + q) (Fin.append b u)} (eq : K = L)
    (witness : PacketRegimeWitness K) (a : ℕ) :
    (eq ▸ witness : PacketRegimeWitness L).point a = witness.point a := by
  subst L
  rfl

/-- The selected evaluated library is ready for further operations.
Its projected reference tail comes from that same library.
Source: `04-calculus.tex:197–241,675–687,943–953,1068–1105`. -/
theorem PreparedRawLibrary.realizedEvaluation {fs : Fin s → PacketFormula (d + 1) (n + q) m k}
    (evaluation : PreparedEvaluation oldLater Y A fs)
    (library : PreparedRawLibrary newLater graph evaluation.fields)
    (context : S.context = (Y 0).core) :
    PreparedRawReady newLater library.slots ∧
      ∃ sub : ℕ → ℕ, StrictMono sub ∧
        RegimeAt (library.slots 0).core (fun a => eraseGraphState (A.point (sub a))) := by
  let base : PacketRegimeWitness S.context := context.symm ▸ A
  have point (a : ℕ) : base.point a = A.point a := cast_regime_point context.symm A a
  exact ⟨PreparedRawLibrary.ready_of_context newLater library evaluation.ready.2.1, by simpa only [point] using library.selected_regime base⟩

/-- Realizing the selected solved cores gives a prepared product and its
actual projected cofinal reference sequence.
Source: `04-calculus.tex:210–241,675–687,943–953,1018–1105`. -/
theorem preparedStoredRealizedAt {Z : Fin (d + 1) → PacketCore graph.Lift F n b}
    (record : PreparedRecorded newLater (Z 0) Z) (frame : SharedFrame Z)
    (pulled : ∀ i, PulledSlot graph (Y i) (Z i))
    (cofinal : RoomCofinal (Y 0).core (Z 0)) (positive : ∀ i, (Y i).Positive) :
    ∃ common : SeparateCommon Z,
      PreparedRawReady newLater (fields Z common) ∧
        ∃ sub : ℕ → ℕ, StrictMono sub ∧
          RegimeAt (fields Z common 0).core (fun a => eraseGraphState (A.point (sub a))) := by
  let common := common_of_graphSlots positive record.complex frame pulled
  have out := solverReady_fields _ common
  refine ⟨common, ⟨record, out.2.1 0, out.2.2.1, out.2.2.2⟩, ?_⟩
  refine regimeAt_of_free_tail A (Z 0) (fun a => eraseGraphState (A.point a)) (cofinal A) ?_ ?_
  · apply tendsto_pi_nhds.mpr
    intro i
    simpa only [eraseGraphState, Fin.append_left] using tendsto_pi_nhds.mp A.ordinary_converges (Fin.castAdd q i)
  · intro a i
    exact Fin.append_right _ _ _

/-- Realize the actual positive stored fields and keep the calculated
arrays, wide output, cofinal room and the literal projected reference.
Source: `04-calculus.tex:210–241,675–687,943–953,1018–1105`. -/
theorem PreparedStoredOn.realized (stored : PreparedStoredOn newLater graph Y)
    (positive : ∀ i, (Y i).Positive) :
    ∃ (Z : Fin (d + 1) → PacketCore graph.Lift F n b) (common : SeparateCommon Z),
      let out := fields Z common
      SolverReady out ∧ PreparedRawReady newLater out ∧
        (∀ i, PulledSlot graph (Y i) (Z i)) ∧
        (∀ i, CalculatedScalar graph (Y i) (Z i)) ∧
        CalculatedBackgrounds graph (Z 0) ∧ WideFrame (Z 0) ∧ RoomCofinal (Y 0).core (Z 0) ∧
        ∃ sub : ℕ → ℕ, StrictMono sub ∧ RegimeAt (out 0).core (fun a => eraseGraphState (A.point (sub a))) := by
  obtain ⟨Z, record, frame, pulled, arrays, backgrounds, wide, cofinal⟩ := stored
  obtain ⟨common, ready, reference⟩ := preparedStoredRealizedAt (A := A) record frame pulled cofinal positive
  exact ⟨Z, common, solverReady_fields _ common, ready, pulled, fun i => arrays i (positive i),
    backgrounds, wide, cofinal, reference⟩

#print axioms PreparedRawLibrary.realizedEvaluation
#print axioms preparedStoredRealizedAt
#print axioms PreparedStoredOn.realized

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
