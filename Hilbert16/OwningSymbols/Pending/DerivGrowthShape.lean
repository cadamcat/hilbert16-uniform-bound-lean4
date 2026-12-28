import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.DerivAtlasDef
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.GrowthLabels
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.Tails
/-! # The parts of the derivative tail's growth constant read only the shape of the request -/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
  {g : Bool → LiftedFunction Tag (n + k)}

/-- The parts of the derivative tail's growth constant read only the shape of the request. Source: 03-separation.tex:93–103; 04-calculus.tex:101–127,245–313. -/
theorem derivGrowth_sameShape (T : PacketTailCore C D p π g) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)
    {L L' : PacketRequest m n k b} (h : L.SameGrowthShape L') :
    (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot L).SameGrowthShape
        (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot L') ∧
      (∀ K q, symGrowth T slot σ L K q = symGrowth T slot σ L' K q) ∧
      derivGrowthExtra T slot σ L = derivGrowthExtra T slot σ L' := by
  unfold PacketRequest.SameGrowthShape at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hU : derivChildUses T.atlas (symAtlas T.atlas σ) p L =
      derivChildUses T.atlas (symAtlas T.atlas σ) p L' := by
    simp only [derivChildUses, h3]
  have hS : ∀ q : Fin m,
      (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q L).SameGrowthShape
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q L') := by
    intro q
    simp only [PacketRequest.SameGrowthShape, derivSymbolRequest, h1, h2, h3, h4, and_self]
  refine ⟨?_, ?_, ?_⟩
  · simp only [PacketRequest.SameGrowthShape, derivTailRequest, h1, h2, h3, h4, hU, and_self]
  · intro K q
    by_cases hpq : p ≤ q
    · simp only [symGrowth, hpq, ↓reduceDIte]
      exact (σ q hpq).growth_sameShape _ _ (hS q) K
    · simp only [symGrowth, hpq, ↓reduceDIte]
  · simp only [derivGrowthExtra, tailGrowthLabels, h1, h2, h4]

end Hilbert16.OwningSymbols
