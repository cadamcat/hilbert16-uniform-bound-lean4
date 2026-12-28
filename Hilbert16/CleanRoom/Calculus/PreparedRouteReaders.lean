import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.PreparedRouteEvaluatedSolves
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRouteHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawStack
import Hilbert16.CleanRoom.Calculus.PreparedRouteRegularStep
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # The next reached charts of the prepared calculation -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom.Route

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T Tag : Type} {m₀ k₀ n₀ m n k q d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {b : Space n} {u : Space q} {P : RealPacketField T F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {later : LaterWordsFamily} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)} {B : PacketRegimeWitness (Y 0).core}

/-- The prepared instance of the regular square solver. Its input
evaluation service records one stored list and the actual evaluations
selected before reading their fitted estimates.
Source: `04-calculus.tex:210–241,663–694,927–1105`. -/
def PreparedSolvesEverySquare (later : LaterWordsFamily) : Prop :=
  ∀ {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
    {P : OrdinaryImplicitProblem Tag F n q b u} (S : RealSquarePacketSystem P),
    SolvesPreparedCuts (@later m (n + q) k (Fin.append b u)) (@later m n k b) S

/-- Select the actual prepared list for the current positive history.
Source: `04-calculus.tex:34–77,197–241,663–694,1068–1087`. -/
def PreparedServedHistories (later : LaterWordsFamily) (source : RootCertificate P A) : Prop :=
  ∀ {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
    {free : Fin k₀ ↪o Fin k} {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
    {B : PacketRegimeWitness (Y 0).core}, PreparedChain later source free Y B →
    Nonempty (PreparedEvaluationService (@later m (n + q) k (Fin.append b u)) Y B)

/-- At the regular square of a reached history, select one service
and the successor on that service. Each evaluated list is pulled back
to the same sheet using its own selected cut.
Source: `04-calculus.tex:210–241,663–694,927–939,1018–1087`. -/
def PreparedSolvesReachedSquares (later : LaterWordsFamily) (source : RootCertificate P A) : Prop :=
  ∀ {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
    {free : Fin k₀ ↪o Fin k} {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
    {B : PacketRegimeWitness (Y 0).core} (H : PreparedChain later source free Y B)
    (idx : Fin q → Fin (d + 1)) (reg : Stage.Regular Y idx),
    Nonempty (PreparedEvaluationService (@later m (n + q) k (Fin.append b u)) Y B) →
    ∃ (service : PreparedEvaluationService (@later m (n + q) k (Fin.append b u)) Y B)
      (step : PreparedRegularStep (@later m n k b) (Stage.system Y idx H.solverReady reg) Y B),
      ∀ s (fs : Fin s → PacketFormula (d + 1) (n + q) m k)
        (valid : ∀ i, Stage.wellFormed Y B (fs i)),
        PreparedRawLibrary (@later m n k b) step.graph (service.evaluate s fs valid).evaluation.fields

/-- A raw stack which does not index a positive history supplies the
same selected-list service for its actual regular subsystem.
Source: `04-calculus.tex:197–241,663–694,943–953,1068–1105`. -/
def PreparedRawServedLists (later : LaterWordsFamily) (source : RootCertificate P A) : Prop :=
  ∀ {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
    {free : Fin k₀ ↪o Fin k} {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
    {B : PacketRegimeWitness (Y 0).core}, PreparedRawStack later source free Y B →
    (¬ Nonempty (PreparedChain later source free Y B)) →
    Nonempty (PreparedEvaluationService (@later m (n + q) k (Fin.append b u)) Y B)

/-- The graph and successor of the actual positive history use its own
prepared evaluation service. Source: `04-calculus.tex:210–241,943–953,1068–1105`. -/
theorem prepared_history_step (H : PreparedChain later source free Y B)
    (served : PreparedServedHistories later source) (solves : PreparedSolvesReachedSquares later source)
    (idx : Fin q → Fin (d + 1)) (reg : Stage.Regular Y idx) :
    ∃ step : PreparedRegularStep (@later m n k b) (Stage.system Y idx H.solverReady reg) Y B,
      Nonempty (PreparedChain later source free step.slots step.regime) := by
  obtain ⟨_, step, _⟩ := solves H idx reg (served H)
  exact ⟨step, ⟨H.implicit idx H.solverReady reg step⟩⟩

#print axioms prepared_history_step

end Hilbert16.CleanRoom.Route
