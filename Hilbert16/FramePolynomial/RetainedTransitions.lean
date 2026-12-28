import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.HeldContextItems
import Hilbert16.FramePolynomial.Plan
/-! # Retaining the original transitions in a polynomial context

Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:245–285,291–313`. -/

noncomputable section
namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint

variable {m n k : ℕ} {b : Space n}

/-- Trace a prepared polynomial entry to the displayed request at
the same level. On a retained band its origin is already present
and the earlier preparation supplies the entry on the context.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:245–285,291–313`. -/
theorem framePolyBase_keepsJoinedTransitions
    {S O R X Y : PacketRequest m n k b}
    {prepare : PacketRequest m n k b → PacketRequest m n k b}
    (later : LaterRequestExtension (S.frameOverlay O) R)
    (paid : (prepare X).Refines O)
    (sources : TransitionOrigins R.transitions S.transitions Y.transitions X.transitions)
    (origins : TransitionOrigins Y.transitions X.transitions
      (prepare Y).transitions (prepare X).transitions) :
    O.KeepsJoinedTransitions (framePolyBase prepare Y R) := by
  intro t ht hj
  obtain ⟨u, hu, eq, keep⟩ := (sources.trans origins) t ht
  exact paid.2.2.2.2.2.2.1 t (keep (later.2.2.2.2.2.2 u hu (eq.symm ▸ hj)))

end Hilbert16.FramePolynomial
