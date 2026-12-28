import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteEvaluatedSolves
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRouteHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteHistoryExact
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.PreparedRouteReaders
import Hilbert16.CleanRoom.Calculus.PreparedRouteRegularStep
import Hilbert16.CleanRoom.Calculus.PreparedRouteZeroBase
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # The selected dimension-lowering derivative graph -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T Tag : Type} {m₀ n₀ k₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {b : Space n} {u : Space 1} {P : RealPacketField T F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {later : LaterWordsFamily} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core}

/-- One regular derivative graph supplies both its actual stored
history and its pulled finite list of center formulas.
Source: `04-calculus.tex:210–241,943–953,1068–1105`; `05-elimination.tex:710–748`. -/
theorem prepared_center_graph (H : PreparedChain later source free Y B)
    (served : PreparedServedHistories later source) (solves : PreparedSolvesReachedSquares later source)
    (i : Fin (d + 1)) (reg : Stage.Regular Y (fun _ : Fin 1 => i)) :
    let S := Stage.system Y (fun _ : Fin 1 => i) H.solverReady reg
    ∃ (service : PreparedEvaluationService (@later m (n + 1) k (Fin.append b u)) Y B)
      (step : PreparedRegularStep (@later m n k b) S Y B),
      Nonempty (PreparedChain later source free step.slots step.regime) ∧
        ∀ s (fs : Fin s → PacketFormula (d + 1) (n + 1) m k)
          (valid : ∀ j, Stage.wellFormed Y B (fs j)),
          PreparedRawLibrary (@later m n k b) step.graph (service.evaluate s fs valid).evaluation.fields := by
  let idx : Fin 1 → Fin (d + 1) := fun _ => i
  obtain ⟨service, step, libraries⟩ := solves H idx reg (served H)
  exact ⟨service, step, ⟨H.implicit idx H.solverReady reg step⟩, libraries⟩

/-- A cofinal zero sequence of the regular derivative yields an
actual exact history with one fewer ordinary input.
Source: `04-calculus.tex:675–687,943–953`; `05-elimination.tex:710–729`. -/
theorem prepared_center_of_frequent_zero (H : PreparedChain later source free Y B) (through : H.Through)
    (rootZero : ∀ a, P.value (A.point a) = 0)
    (served : PreparedServedHistories later source) (solves : PreparedSolvesReachedSquares later source)
    (i : Fin (d + 1)) (reg : Stage.Regular Y (fun _ : Fin 1 => i))
    (frequent : ∃ᶠ a in atTop, (Y i).value (B.point a) = 0) :
    ∃ (clock : ℕ → ℕ) (grows : StrictMono clock),
      let J := H.subsequence clock grows
      ∃ (step : PreparedRegularStep (@later m n k b)
          (Stage.system Y (fun _ : Fin 1 => i) J.solverReady reg) Y (reindex B clock grows))
        (sub : ℕ → ℕ) (strict : StrictMono sub),
      let K := (J.implicit (fun _ : Fin 1 => i) J.solverReady reg step).subsequence sub strict
      K.Through ∧ ∀ a, (step.slots 0).value ((reindex step.regime sub strict).point a) = 0 := by
  obtain ⟨clock, grows, zero⟩ := extraction_of_frequently_atTop frequent
  let J := H.subsequence clock grows
  obtain ⟨step, _⟩ := prepared_history_step J served solves (fun _ : Fin 1 => i) reg
  obtain ⟨sub, strict, hit⟩ := J.through_implicit_tail step (H.through_subsequence through clock grows)
    (Eventually.of_forall fun a _ => zero a)
  let K := (J.implicit (fun _ : Fin 1 => i) J.solverReady reg step).subsequence sub strict
  exact ⟨clock, grows, step, sub, strict, hit, K.zero_on_anchors hit rootZero⟩

#print axioms prepared_center_graph
#print axioms prepared_center_of_frequent_zero

end Hilbert16.CleanRoom.Route
