import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.SourceControls.ResponseControls
/-! # Source factors and common precision on one displayed response

Source: 03-separation.tex:174–204; 04-calculus.tex:407–452.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The common stored precision is retained separately from the precision
and cost bounds of each individual source of the same output response. -/
structure DisplayedResponsePrecisionControls {C Q : PacketCore Tag F n b}
    {R S : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {A' : ControlledPacketTests F b S ι}
    {E : ∀ i, PacketFlagEvaluation C (A.test i)}
    {E' : ∀ i, PacketFlagEvaluation Q (A'.test i)}
    (base : FlagPacketResponse A E) (output : FlagPacketResponse A' E') : Prop
    extends DisplayedResponseControls base output where
  common_precision : (1 / 2 : ℝ) * base.bounds.sourcePrecision ≤ output.bounds.sourcePrecision

end Hilbert16.ExponentialMonomial
