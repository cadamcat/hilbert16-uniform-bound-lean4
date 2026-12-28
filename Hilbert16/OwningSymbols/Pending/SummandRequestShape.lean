import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SumDefs
/-! # The summand request of requests of the same shape have the same shape -/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The summand child uses depend on a request only through its transitions. -/
private theorem summandChildUses_congr_transitions (V₁ V₂ : PacketAtlas Tag F n b)
    {L L' : PacketRequest m n k b} (ht : L.transitions = L'.transitions) :
    summandChildUses V₁ V₂ L = summandChildUses V₁ V₂ L' := by
  unfold summandChildUses
  rw [ht]

/-- The summand request of requests of the same shape have the same shape. Source: 03-separation.tex:93–103; 04-calculus.tex:101–127,245–313. -/
theorem summandRequest_sameShape (V₁ V₂ : PacketAtlas Tag F n b) {L L' : PacketRequest m n k b}
    (h : L.SameGrowthShape L') : (summandRequest V₁ V₂ L).SameGrowthShape (summandRequest V₁ V₂ L') := by
  unfold PacketRequest.SameGrowthShape at h ⊢
  obtain ⟨hl, hd, ht, hder⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hl
  · dsimp only [summandRequest]
    rw [hd, summandChildUses_congr_transitions V₁ V₂ ht]
  · dsimp only [summandRequest]
    rw [ht]
  · exact hder

end Hilbert16.OwningSymbols
