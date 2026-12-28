import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.SymbolDemand
/-! # The word bound reads only the words -/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The word bound reads only the words. Source: 03-separation.tex:93–103; 04-calculus.tex:101–127,245–313. -/
theorem wordBound_sameShape {L L' : PacketRequest m n k b} (h : L.SameGrowthShape L') :
    wordBound L = wordBound L' := by
  rw [wordBound, wordBound, h.2.2.2]

end Hilbert16.OwningSymbols
