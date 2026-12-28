import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalRecords.TerminalFiniteKernelRegimes
/-! # Independent call chambers under coordinate embeddings -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalRecords
open scoped Topology

/-- Coordinate embeddings retain the mixed auxiliary coordinate whenever
its unbalanced guard is required. Clock arguments and bounded copies remain
independent throughout the construction.
Source: 10-terminal.tex:890–945; 11-counting.tex:838–871. -/
theorem terminalLargeClockRegime_rename {D D' : ℕ} (P : PrimitiveCall D) (embed : Fin D ↪ Fin D')
    (z : ℕ → Space D')
    (regime : TerminalLargeClockRegime P (fun n j => z n (embed j))) :
    TerminalLargeClockRegime (renameCall P embed) z := by
  cases hm : P.primitive.model <;>
    simp only [TerminalLargeClockRegime, renameCall, hm, PrimitiveCall.arguments,
      Function.Embedding.trans_apply] at regime ⊢
  · exact regime
  · exact regime
  · exact regime
  · exact regime
  · refine ⟨regime.1, regime.2.1, regime.2.2.1, regime.2.2.2.1, ?_⟩
    intro h
    obtain ⟨i, hi⟩ := regime.2.2.2.2 h
    exact ⟨embed i, hi⟩

def terminalCallRoom_rename {D D' : ℕ} (P : PrimitiveCall D) (embed : Fin D ↪ Fin D')
    (z : ℕ → Space D') (room : LargeTerminalCallRoom P (fun n j => z n (embed j))) :
    LargeTerminalCallRoom (renameCall P embed) z where
  ordinaryLimit := room.ordinaryLimit
  radius := room.radius
  radius_positive := room.radius_positive
  ordinary_converges := room.ordinary_converges
  constraintCount := room.constraintCount
  coefficient := room.coefficient
  lower := room.lower
  admitted := room.admitted
  margin := room.margin
  regime := terminalLargeClockRegime_rename P embed z room.regime

def terminalCallRegime_rename {D D' : ℕ} (P : PrimitiveCall D) (embed : Fin D ↪ Fin D')
    (z : ℕ → Space D') (regime : TerminalCallSequenceRegime P (fun n j => z n (embed j))) :
    TerminalCallSequenceRegime (renameCall P embed) z := by
  cases regime with
  | ordinary limit radius positive converges extension analytic identity =>
      exact .ordinary limit radius positive converges extension analytic identity
  | large room => exact .large (terminalCallRoom_rename P embed z room)

def terminalExtendedCallRegime {a d : ℕ} (r : ℕ) (P : PrimitiveCall (a + d))
    (sequence : ℕ → Space (a + d)) (extended : ℕ → Space (a + (d + r)))
    (hproject : ∀ n, terminalExtensionOldProjection a d r (extended n) = sequence n)
    (regime : TerminalCallSequenceRegime P sequence) :
    TerminalCallSequenceRegime (terminalExtendCall r P) extended := by
  apply terminalCallRegime_rename
  have heq : (fun n j => extended n (terminalExtensionOldEmbedding a d r j)) = sequence := by
    funext n
    exact (terminalExtensionOldEmbedding_projection _).trans (hproject n)
  rw [heq]
  exact regime

end Hilbert16.RawPackets
