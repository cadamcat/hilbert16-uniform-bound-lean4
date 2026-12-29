import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundTailTransport
import Hilbert16.IndependentDerivatives.SourceControls.Pending.PrefixTailFactors
/-! # Reachable background tails with their original source controls

Source: 03-separation.tex:62–76,238–253; 04-calculus.tex:141–158,403–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Prefix augmentation transports the very full bounds selected by the
input supplier, retaining its factor before every family.
Source: 03-separation.tex:62–76,174–204; 04-calculus.tex:141–158,403–489. -/
theorem prefixTail_factorTransport {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {root : Bool → LiftedFunction Tag (n + k)}
    (T : PacketTailCore C D p π root) (theta : PacketRequest m n k b → ℝ)
    (hT : TailFactorTransport T theta) :
    TailFactorTransport (prefixTailCoreOf T) theta := by
  intro R hR hG W hW ι A E B K hK hside
  obtain ⟨TB, hTB⟩ := hT R hR hG W hW ι A E B K hK hside
  exact ⟨prefixTailBoundsOf p π (fun t ht => (hR.2 t ht).1) TB,
    (prefixTailBoundsOf_factor_output (S := tailRequested p π R) p π
      (fun t ht => (hR.2 t ht).1) TB hTB).1⟩

/-- The actual background tail with its fixed prefix path retained.
Source: 03-separation.tex:62–76,238–253; 04-calculus.tex:141–158. -/
def backgroundReachableTailCoreOf (C : PacketCore Tag F n b) (D : PacketData C)
    (l p : Fin m) (π : Space p.val) :
    PacketTailCore C D p π (fun sign => (C.backgroundAtlas l).raw sign ⟨p.castSucc, π⟩) :=
  prefixTailCoreOf (backgroundTailCoreOf C D l p π)

/-- The actual background supplier fixes factor one before the requests and
families. Prefix augmentation retains the same selected source terms.
Source: 03-separation.tex:174–204; 04-calculus.tex:141–158,403–489. -/
theorem backgroundReachableTail_factorTransport (C : PacketCore Tag F n b) (D : PacketData C)
    (l p : Fin m) (π : Space p.val) :
    TailFactorTransport (backgroundReachableTailCoreOf C D l p π) (fun _ => 1) :=
  prefixTail_factorTransport (backgroundTailCoreOf C D l p π) (fun _ => 1)
    (backgroundTail_factorTransport C D l p π)

end Hilbert16.IndependentDerivatives
