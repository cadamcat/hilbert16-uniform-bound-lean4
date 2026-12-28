import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.SumTailTransport
import Hilbert16.IndependentDerivatives.SourceControls.ZeroTailTransport
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.Tails
/-! # Literal finite sums of coefficient tails

Source: 03-separation.tex:174–205; 04-calculus.tex:245–313,403–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A finite sum built from literal sum tails and the literal zero tail. -/
def finiteSumCoefOf (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (π : Space p.val) (xs : List (CoefTail C D p π)) : CoefTail C D p π :=
  xs.foldr sumCoefOf (zeroCoefOf C D p π)

/-- The factor of the finite sum. Every recursive request is determined by
its actual two summand atlases before any controlled family is chosen. -/
def finiteSumSourceFactor (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (π : Space p.val)
    (theta : CoefTail C D p π → PacketRequest m n k b → ℝ) :
    List (CoefTail C D p π) → PacketRequest m n k b → ℝ
  | [], _ => 1
  | x :: xs, R =>
    let S := summandRequest x.tail.atlas (finiteSumCoefOf C D p π xs).tail.atlas R
    min (theta x S) (finiteSumSourceFactor C D p π theta xs S)

end Hilbert16.IndependentDerivatives
