import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.IndependentDerivatives.SourceControls.ProductTailTransport
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.Pending.TailNormal
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.Tails
/-! # Source factors for the installed product of coefficient tails

Source: 03-separation.tex:174–205; 04-calculus.tex:245–313,403–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The installed product uses the literal product of the same normalized
factors. Their source half minimum is fixed at the actual finite factor
requests before the family; one full output bound retains both source factors.
Source: 03-separation.tex:174–205; 04-calculus.tex:245–313,403–489. -/
theorem coefTailMul_factorTransport {C : PacketCore Tag F n b}
    {D : PacketData C} {p : Fin m} {π π' : Space p.val}
    (G : CoefTail C D p π) (H : CoefTail C D p π')
    (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l)
    (theta₁ theta₂ : PacketRequest m n k b → ℝ)
    (h₁ : TailFactorTransport G.tail theta₁) (h₂ : TailFactorTransport H.tail theta₂) :
    TailFactorTransport (G.mul H hπ hπ' (tailProductControl_of_origins h₁ h₂)).tail
      (fun R => min (theta₁ (factorRequest (normalTailCoreOf G.tail).atlas
          (normalTailCoreOf H.tail).atlas true R))
        (theta₂ (factorRequest (normalTailCoreOf G.tail).atlas
          (normalTailCoreOf H.tail).atlas false R)) / 2) :=
  productTail_factorTransport G.tail H.tail hπ hπ' theta₁ theta₂ h₁ h₂

end Hilbert16.IndependentDerivatives
