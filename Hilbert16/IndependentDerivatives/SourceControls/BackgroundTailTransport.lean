import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundTail
import Hilbert16.OwningSymbols.TailDemandWords
/-! # An actual background tail with a source supplier

Source: 03-separation.tex:91–205; 04-calculus.tex:101–158,403–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The background construction fixes factor one before the request and
family. Each full bound witness is returned with its own source certificate.
Source: 03-separation.tex:91–205; 04-calculus.tex:101–158,403–489. -/
theorem backgroundTail_factorTransport (C : PacketCore Tag F n b) (D : PacketData C)
    (l p : Fin m) (π : Space p.val) :
    TailFactorTransport (backgroundTailCoreOf C D l p π) (fun _ => 1) := by
  intro R hR hG W hW ι A E B _K _hK _hside
  exact ⟨(backgroundTailBoundsOf C l p π R hR hG W hW ι A E B).val,
    (backgroundTailBoundsOf C l p π R hR hG W hW ι A E B).property⟩

end Hilbert16.IndependentDerivatives

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
  {π π' : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}

end Hilbert16.OwningSymbols
