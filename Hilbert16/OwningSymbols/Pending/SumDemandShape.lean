import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SumAtlasDef
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.OwningSymbols.Tails
/-! # The sum tail demand of requests of the same shape have the same shape -/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
  {g h : Bool → LiftedFunction Tag (n + k)}

/-- Adding the two roots of a tail to its labels keeps equal shapes equal. -/
private theorem sumDemandShape_tailRequested (p : Fin m) (π : Space p.val)
    {L L' : PacketRequest m n k b} (h : L.SameGrowthShape L') :
    (tailRequested p π L).SameGrowthShape (tailRequested p π L') := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold PacketRequest.SameGrowthShape tailRequested
  simp only [h1, h2, h3, h4, and_self]

/-- The union of two finite requests of the same shapes has the same shape. -/
private theorem sumDemandShape_union {X X' Y Y' : PacketRequest m n k b}
    (hX : X.SameGrowthShape X') (hY : Y.SameGrowthShape Y') :
    (unionReq X Y).SameGrowthShape (unionReq X' Y') := by
  obtain ⟨h1, h2, h3, h4⟩ := hX
  obtain ⟨g1, g2, g3, g4⟩ := hY
  unfold PacketRequest.SameGrowthShape unionReq
  simp only [h1, h2, h3, h4, g1, g2, g3, g4, and_self]

/-- Requests of the same shape have summand requests of the same shape. -/
private theorem sumDemandShape_summand (V₁ V₂ : PacketAtlas Tag F n b)
    {L L' : PacketRequest m n k b} (h : L.SameGrowthShape L') :
    (summandRequest V₁ V₂ L).SameGrowthShape (summandRequest V₁ V₂ L') := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold PacketRequest.SameGrowthShape summandRequest summandChildUses
  simp only [h1, h2, h3, h4, and_self]

/-- The sum tail demand of requests of the same shape have the same shape. Source: 03-separation.tex:93–103; 04-calculus.tex:101–127,245–313. -/
theorem sumLeafDemand_sameShape (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π h)
    {E E' : PacketRequest m n k b} (hE : PrefixTailRequest p π E) (hE' : PrefixTailRequest p π E')
    (hs : E.SameGrowthShape E') :
    (sumLeafDemand T₁ T₂ E hE).SameGrowthShape (sumLeafDemand T₁ T₂ E' hE') := by
  have hD : (sumDemand T₁ T₂ E hE).SameGrowthShape (sumDemand T₁ T₂ E' hE') := by
    unfold sumDemand firstSummandDemand secondSummandDemand
    exact sumDemandShape_union
      (sumDemandShape_union (sumDemandShape_tailRequested p π hs)
        (T₁.demand_sameShape _ _ _ _ (sumDemandShape_summand T₁.atlas T₂.atlas hs)))
      (T₂.demand_sameShape _ _ _ _ (sumDemandShape_summand T₁.atlas T₂.atlas hs))
  obtain ⟨h1, h2, h3, h4⟩ := hD
  exact ⟨h1, h2, h3, h4⟩

end Hilbert16.OwningSymbols
