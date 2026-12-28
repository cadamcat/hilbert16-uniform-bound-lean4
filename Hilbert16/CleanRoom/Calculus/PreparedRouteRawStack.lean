import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaState
import Hilbert16.CleanRoom.Calculus.PreparedRouteHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteMove
import Hilbert16.CleanRoom.Calculus.PreparedRouteNarrow
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.PreparedRouteStore
import Hilbert16.CleanRoom.Calculus.WindowComparisonNativeGraph
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawPullback
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
/-! # Finite stacks with the prepared raw operands -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft Hilbert16.CleanRoom.PacketFormula Hilbert16.LocalElimination

section Selection

variable {Tag : Type} {m n k d t : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {later : LaterWordsFamily}

namespace JointGrowth.LaterWordsDraft.PreparedRawReady

/-- A visible selection that keeps the context retains the prepared
record and the common real room. Source: `04-calculus.tex:223–241,1068–1105`. -/
theorem select_head (ready : PreparedRawReady (@later m n k b) Y) (index : Fin (t + 1) → Fin (d + 1))
    (head : index 0 = 0) : PreparedRawReady (@later m n k b) (Y ∘ index) := by
  have first : (Y ∘ index) 0 = Y 0 := congrArg Y head
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [first]
    exact ready.1.select index
  · rw [first]
    exact ready.2.1
  · rw [first]
    exact fun i => ready.2.2.1 (index i)
  · intro i
    rw [first]
    exact ready.2.2.2 (index i)

end JointGrowth.LaterWordsDraft.PreparedRawReady

/-- Storing a raw result keeps the old context positive regardless of the
sign of the result's leading order. Source: `04-calculus.tex:191–241,1068–1105`. -/
theorem PacketFormula.PreparedState.Reading.stored_rawReady {S : PreparedState (@later m n k b) Y B}
    {v : Space (n + k) → ℝ} (read : S.Reading v) :
    PreparedRawReady (@later m n k b) read.stored := by
  have head : read.storedSlot 0 = 0 := by
    rw [PreparedState.Reading.storedSlot,
      show (0 : Fin (d + 1 + 1)) = (0 : Fin (d + 1)).castSucc from Fin.ext rfl,
      Fin.snoc_castSucc, read.next.first]
  exact read.next.ready.select_head read.storedSlot head

end Selection

/-- The selected raw operands remain available after each regular solve.
A raw store and an ordinary move retain the actual prepared list.
Source: `04-calculus.tex:191–241,943–953,1068–1105`. -/
inductive PreparedRawStack {T : Type} {m₀ k₀ n₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
    {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
    (later : LaterWordsFamily) (source : RootCertificate P A) {m k : ℕ} {F : FlagSignature m k}
    (free : Fin k₀ ↪o Fin k) :
    {Tag : Type} → {n d : ℕ} → {b : Space n} →
    (Y : Fin (d + 1) → RealPacketField Tag F n b) → PacketRegimeWitness (Y 0).core → Type 1
  | start {Tag : Type} {n d : ℕ} {b : Space n}
      {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
      (history : PreparedChain (@later) source free Y B) :
      PreparedRawStack (@later) source (F := F) free Y B
  | store {Tag : Type} {n d : ℕ} {b : Space n}
      {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
      (earlier : PreparedRawStack (@later) source (F := F) free Y B)
      (prepared : PreparedRawReady (@later m n k b) Y) (f : PacketFormula (d + 1) n m k)
      (valid : Stage.wellFormed Y B f)
      (read : (PreparedState.initial (A := B) prepared).Reading (f.value Y)) :
      PreparedRawStack (@later) source (F := F) free read.stored read.storedMap.anchors
  | move {Tag : Type} {n l d : ℕ} {b : Space n} {c : Space l}
      {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
      (earlier : PreparedRawStack (@later) source (F := F) free Y B) (M : Move b c)
      (step : Move.PreparedMove (@later m l k c) M Y B) :
      PreparedRawStack (@later) source (F := F) free step.slots step.regime
  | narrow {Tag : Type} {n d : ℕ} {b : Space n}
      {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
      (earlier : PreparedRawStack (@later) source (F := F) free Y B) (U : Set (Space n)) (W : Set (Space k))
      (prepared : PreparedRawReady (@later m n k b) Y) (cut : PreparedCut Y B U W) :
      PreparedRawStack (@later) source (F := F) free (cut.slots prepared) (cut.scalarMap prepared).anchors
  | subsequence {Tag : Type} {n d : ℕ} {b : Space n}
      {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
      (earlier : PreparedRawStack (@later) source (F := F) free Y B) (sub : ℕ → ℕ) (strict : StrictMono sub) :
      PreparedRawStack (@later) source (F := F) free Y (reindex B sub strict)
  | solve {Tag : Type} {n d q s : ℕ} {b : Space n} {u : Space q}
      {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)} {B : PacketRegimeWitness (Y 0).core}
      (earlier : PreparedRawStack (@later) source (F := F) free Y B)
      (idx : Fin q → Fin (d + 1)) (ready : Stage.SolverReady (Stage.subsystem Y idx))
      (regular : Stage.Regular (Stage.subsystem Y idx) Fin.succ)
      (room : PacketRealImplicitRoom (Stage.system (Stage.subsystem Y idx) Fin.succ ready regular))
      (branch : RealOrdinaryBranch room.problem) (graph : LiftedImplicitGraph _ room branch)
      (comparison : WindowComparisonGraph graph)
      (fs : Fin s → PacketFormula (d + 1) (n + q) m k) (valid : ∀ i, Stage.wellFormed Y B (fs i))
      (evaluation : PreparedEvaluation (@later m (n + q) k (Fin.append b u)) Y B fs)
      (library : PreparedRawLibrary (@later m n k b) graph evaluation.fields)
      (sub : ℕ → ℕ) (strict : StrictMono sub)
      (along : RegimeAt (library.slots 0).core (fun a => eraseGraphState (B.point (sub a)))) :
      PreparedRawStack (@later) source (F := F) free library.slots along.choose

namespace PreparedRawStack

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {b : Space n} {P : RealPacketField T F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {later : LaterWordsFamily} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- The current raw context stays positive and supplies the common
prepared record even when some old operands have negative order. -/
theorem ready (H : PreparedRawStack later source free Y B) : PreparedRawReady (@later m n k b) Y := by
  induction H with
  | start history => exact history.ready.1
  | store _ _ _ _ read _ => exact read.stored_rawReady
  | move _ _ step ih => exact step.ready ih.2.1
  | narrow _ _ _ prepared cut _ => exact cut.rawReady prepared
  | subsequence _ _ _ ih => exact ih
  | solve _ _ _ _ _ _ _ _ _ _ evaluation library _ _ _ _ =>
    exact PreparedRawLibrary.ready_of_context _ library evaluation.ready.2.1

variable {q : ℕ} {u : Space q} {Z : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {V : PacketRegimeWitness (Z 0).core}

/-- A regular subsystem needs positivity of just its selected equations
and the context. Source: `04-calculus.tex:210–241,943–953,1068–1105`. -/
theorem subsystem_ready (H : PreparedRawStack later source free Z V) (idx : Fin q → Fin (d + 1))
    (positive : ∀ i, (Z (idx i)).Positive) : Stage.SolverReady (Stage.subsystem Z idx) := by
  let select : Fin (q + 1) → Fin (d + 1) := Fin.cons 0 idx
  have head : select 0 = 0 := Fin.cons_zero _ _
  have same : Stage.subsystem Z idx = Z ∘ select := by
    funext j
    induction j using Fin.cases with
    | zero => rfl
    | succ i => simp only [Stage.subsystem, select, Function.comp_apply, Fin.cons_succ]
  have ready := H.ready.select_head select head
  rw [same]
  refine ⟨ready.1.complex, ?_, ready.2.2.1, ready.2.2.2⟩
  intro i
  induction i using Fin.cases with
  | zero => exact H.ready.2.1
  | succ i => simpa only [Function.comp_apply, select, Fin.cons_succ] using positive i

#print axioms PreparedRawStack.ready
#print axioms PreparedRawStack.subsystem_ready

end PreparedRawStack

end Hilbert16.CleanRoom
