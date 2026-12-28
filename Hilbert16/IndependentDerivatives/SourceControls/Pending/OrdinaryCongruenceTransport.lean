import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.Pending.CongruenceSourceFactors
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.Pending.TailCongr
import Hilbert16.OwningSymbols.Tails
/-! # Ordinary source factors for congruent packet tails

Source: 04-calculus.tex:101–127,356–402,407–452.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- For each request and family obtain ONE full TB together with its certificate
from hT. Apply congrTailBoundsFromInput to that same TB and take the source
conjunct of congrTailBoundsFromInput_source_controls. The original demand,
evaluation and side budget reduce definitionally. No canonicality is used. -/
/-- Congruence retains the source factor on the same actual full bounds.
Source: 04-calculus.tex:101–127,356–402,407–452. -/
theorem congrTail_factorTransport
    {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g g' : Bool → LiftedFunction Tag (n + k)}
    (T : PacketTailCore C D p π g) (hp : 0 < p.val)
    (hg : ∀ sign, LiftedGermEquiv (g sign) (g' sign))
    (hind : ∀ sign, (g' sign).IndependentBefore (fun l => (F.freeNode l).val) p.val)
    (hform : ∀ sign, ∃ f : PacketFormula C, LocalPacketFormula C (g' sign) f)
    (theta : PacketRequest m n k b → ℝ) (hT : TailFactorTransport T theta) :
    TailFactorTransport (congrTailCoreOf T hp hg hind hform) theta := by
  intro R hR hG W hW ι A E B K hgrowth hside
  obtain ⟨TB, hTB⟩ := hT R hR hG W hW ι A E B K hgrowth hside
  refine ⟨congrTailBoundsFromInput T hp hg hind hform hR hW A E B TB, ?_⟩
  exact (congrTailBoundsFromInput_source_controls T hp hg hind hform hR hW A E B TB (theta R) hTB).1

end Hilbert16.IndependentDerivatives
