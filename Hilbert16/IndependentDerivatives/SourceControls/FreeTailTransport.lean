import Hilbert16.Blueprint.Controls
import Hilbert16.IndependentDerivatives.SourceControls.Pending.FreeTailFactors
import Hilbert16.OwningSymbols.Pending.FreeSymbolAtlas
/-! # Actual free-node symbol tails with a source supplier

Source: 04-calculus.tex:101–127,356–363.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The constant free-node construction has factor one before every family.
The literal bounds and their certificate are selected together from the same
input bounds; no previous existential choice is used.
Source: 04-calculus.tex:101–127,356–363. -/
theorem freeSymbolTail_factorTransport (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (slot : ComplexDerivativeSlot (n + k)) (l : Fin k) (hl : F.freeNode l = i)
    (V : FreeSymbolAtlas C i slot (freeSymbolValue slot l)) :
    TailFactorTransport (freeSymbolTailOfAtlas C D i slot l hl V).toPacketTailCore
      (fun _ => 1) := by
  intro R hR _hG W _hW ι A E B _K _hK _hside
  have back : R.backstep ≤ W.backstep := _hW.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨freeTailBoundsOf slot l hl V R hR W A E B back,
    (freeTailBoundsOf_factor_output slot l hl V R hR W A E B back).1⟩

end Hilbert16.IndependentDerivatives
