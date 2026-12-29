import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow

/-!
# `SeededFrameAtom`

One declaration of `Hilbert16.Blueprint.FlagCalculus.FramePackage`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A frame packet with its seed condition: the evaluations from which its estimates start (for a
packet in a chart frame, the chart-frame background evaluations with the chart rooms). -/
structure SeededFrameAtom (C : PacketCore Tag F n b) extends FrameAtom C where
  Good : ∀ (R : PacketRequest m n k b) (T : PacketTest F n b R), PacketEvaluation core T → Prop
