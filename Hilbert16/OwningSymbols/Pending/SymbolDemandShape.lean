import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.PacketCalculus.OutputEstimates
/-! # The symbol demand of requests of the same shape have the same shape -/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The symbol demand of requests of the same shape have the same shape. Source: 03-separation.tex:93–103; 04-calculus.tex:101–127,245–313. -/
theorem symbolDemand_sameShape (C : PacketCore Tag F n b) (i : Fin m) (hi : i.val + 1 < m)
    {L L' : PacketRequest m n k b} (h : L.SameGrowthShape L') :
    (symbolDemand C i hi L).SameGrowthShape (symbolDemand C i hi L') := by
  obtain ⟨hl, hd, ht, hw⟩ := h
  unfold PacketRequest.SameGrowthShape
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [symbolDemand, hl]
  · simp only [symbolDemand, symbolBackgroundUses, bandTransitions, hd, ht]
  · simp only [symbolDemand, bandTransitions, ht]
  · simp only [symbolDemand, wordBound, hw]

end Hilbert16.OwningSymbols
