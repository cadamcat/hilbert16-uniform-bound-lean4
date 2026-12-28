import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.SumTailTransport
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.Tails
/-! # Source suppliers for installed coefficient operations

Source: 03-separation.tex:174–205; 04-calculus.tex:245–313,403–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The installed coefficient sum uses the literal sum tail. Its actual full
bounds retain both source factors at the finite summand request, with the
same differentiated bounds and whole source indices. -/
theorem coefTailAdd_factorTransport {C : PacketCore Tag F n b} {D : PacketData C}
    {p : Fin m} {π : Space p.val} (G H : CoefTail C D p π)
    (theta₁ theta₂ : PacketRequest m n k b → ℝ)
    (h₁ : TailFactorTransport G.tail theta₁) (h₂ : TailFactorTransport H.tail theta₂) :
    TailFactorTransport (G.add H).tail
      (fun R => min (theta₁ (summandRequest G.tail.atlas H.tail.atlas R))
        (theta₂ (summandRequest G.tail.atlas H.tail.atlas R))) :=
  sumTail_factorTransport G.tail H.tail theta₁ theta₂ h₁ h₂

end Hilbert16.IndependentDerivatives
