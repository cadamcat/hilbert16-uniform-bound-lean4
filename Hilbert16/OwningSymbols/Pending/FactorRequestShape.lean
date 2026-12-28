import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.GrowthLabels
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.PacketCalculus.RawProductTree
import Hilbert16.PacketCalculus.SourceRequirements
/-! # The factor requests of requests of the same shape have the same shape, and so does the product growth term -/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The factor requests of requests of the same shape have the same shape, and so does the product growth term. Source: 03-separation.tex:93–103; 04-calculus.tex:101–127,245–313. -/
theorem factorRequest_sameShape (V₁ V₂ : PacketAtlas Tag F n b) {L L' : PacketRequest m n k b}
    (h : L.SameGrowthShape L') :
    (∀ left, (factorRequest V₁ V₂ left L).SameGrowthShape (factorRequest V₁ V₂ left L')) ∧
      prodGrowthExtra V₁ V₂ L = prodGrowthExtra V₁ V₂ L' := by
  obtain ⟨hl, hu, ht, hd⟩ := h
  refine ⟨fun left => ?_, ?_⟩
  · have hC : factorTransitionUses V₁ V₂ left L = factorTransitionUses V₁ V₂ left L' := by
      unfold factorTransitionUses
      rw [ht]
    unfold PacketRequest.SameGrowthShape factorRequest factorListedLabels
    simp only [hl, hu, ht, hd, hC, and_self]
  · unfold prodGrowthExtra tailGrowthLabels
    rw [hl, hu, hd]

end Hilbert16.OwningSymbols
