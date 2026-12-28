import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.FreeTail
import Hilbert16.IndependentDerivatives.SourceControls.Pending.FreeTailFactors
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.FreeAtlas
import Hilbert16.OwningSymbols.Pending.FreeSymbolAtlas
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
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

/-- Construct a free-node symbol tail with its actual factor-one supplier.
The selected atlas, full tail and source certificate belong to one construction.
Source: 04-calculus.tex:101–127,356–363. -/
theorem symbolTail_free_with_source_controls (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (slot : ComplexDerivativeSlot (n + k)) (hfree : i ∈ Set.range F.freeNode) :
    ∃ T : SymbolTail C D i slot,
      TailFactorTransport T.toPacketTailCore (fun _ => 1) := by
  obtain ⟨l, hl⟩ := hfree
  obtain ⟨V⟩ := freeSymbolAtlas_exists C i slot l hl
  exact ⟨freeSymbolTailOfAtlas C D i slot l hl V,
    freeSymbolTail_factorTransport C D i slot l hl V⟩

end Hilbert16.IndependentDerivatives
