import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalTailFactors
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.Pending.TailNormal
import Hilbert16.OwningSymbols.Tails
/-! # Full source suppliers for literal normalized tails

Source: 03-separation.tex:62–76,174–204,238–253; 04-calculus.tex:245–268.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Select certified child bounds at the original finite request and normalize
those same bounds. The factor is unchanged and precedes the controlled family. -/
theorem normalTail_factorTransport {C : PacketCore Tag F n b} {D : PacketData C}
    {p : Fin m} {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}
    (T : PacketTailCore C D p π g) (theta : PacketRequest m n k b → ℝ)
    (hT : TailFactorTransport T theta) :
    TailFactorTransport (normalTailCoreOf T) theta := by
  intro R hR hG W hW ι A E B K hK hside
  obtain ⟨TB, hTB⟩ := hT R hR hG W hW ι A E B K hK hside
  exact ⟨normalTailBoundsOf T hR hW A E B TB,
    normalTailBoundsOf_factor_output T hR hW A E B TB (theta R) hTB⟩

end Hilbert16.IndependentDerivatives
