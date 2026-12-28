import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.LeafRoomDemand
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.ProductAtlasDef
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SelectedLeafRoom
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.RawProductTree
import Hilbert16.PacketCalculus.SourceRequirements
/-! # The product tail demand of requests of the same shape have the same shape -/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π π' : Space p.val}
  {g h : Bool → LiftedFunction Tag (n + k)}

/-- The union of two requests of the same shape with two requests of the same shape has
the same shape. -/
private theorem unionReq_sameShape_of {X X' Y Y' : PacketRequest m n k b}
    (hX : X.SameGrowthShape X') (hY : Y.SameGrowthShape Y') :
    (unionReq X Y).SameGrowthShape (unionReq X' Y') := by
  obtain ⟨h1, h2, h3, h4⟩ := hX
  obtain ⟨g1, g2, g3, g4⟩ := hY
  unfold PacketRequest.SameGrowthShape unionReq
  simp only [h1, h2, h3, h4, g1, g2, g3, g4, and_self]

/-- Adding the two roots to a request of the same shape keeps the shape. -/
private theorem tailRequested_sameShape_of (p₀ : Fin m) (σ : Space p₀.val)
    {L L' : PacketRequest m n k b} (hL : L.SameGrowthShape L') :
    (tailRequested p₀ σ L).SameGrowthShape (tailRequested p₀ σ L') := by
  obtain ⟨h1, h2, h3, h4⟩ := hL
  unfold PacketRequest.SameGrowthShape tailRequested
  simp only [h1, h2, h3, h4, and_self]

/-- Factor requests on either side of requests of the same shape have the same shape. -/
private theorem factorRequest_sameShape_of (V₁ V₂ : PacketAtlas Tag F n b) (left : Bool)
    {L L' : PacketRequest m n k b} (hL : L.SameGrowthShape L') :
    (factorRequest V₁ V₂ left L).SameGrowthShape (factorRequest V₁ V₂ left L') := by
  obtain ⟨h1, h2, h3, h4⟩ := hL
  have hC : factorTransitionUses V₁ V₂ left L = factorTransitionUses V₁ V₂ left L' := by
    unfold factorTransitionUses
    rw [h3]
  unfold PacketRequest.SameGrowthShape factorRequest factorListedLabels
  simp only [h1, h2, h3, h4, hC, and_self]

/-- The product tail demand of requests of the same shape have the same shape. Source: 03-separation.tex:93–103; 04-calculus.tex:101–127,245–313. -/
theorem productLeafDemand_sameShape (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π' h)
    (hN₁ : NormalAtlas p π T₁.atlas) (hN₂ : NormalAtlas p π' T₂.atlas)
    {E E' : PacketRequest m n k b} (hE : PrefixTailRequest p (π + π') E)
    (hE' : PrefixTailRequest p (π + π') E') (hs : E.SameGrowthShape E') :
    (productLeafDemand T₁ T₂ hN₁ hN₂ E hE).SameGrowthShape (productLeafDemand T₁ T₂ hN₁ hN₂ E' hE') := by
  have hP : (productDemand T₁ T₂ hN₁ hN₂ E hE).SameGrowthShape
      (productDemand T₁ T₂ hN₁ hN₂ E' hE') := by
    unfold productDemand leftDemand rightDemand
    exact unionReq_sameShape_of
      (unionReq_sameShape_of (tailRequested_sameShape_of p (π + π') hs)
        (T₁.demand_sameShape _ _ _ _ (factorRequest_sameShape_of T₁.atlas T₂.atlas true hs)))
      (T₂.demand_sameShape _ _ _ _ (factorRequest_sameShape_of T₁.atlas T₂.atlas false hs))
  unfold productLeafDemand leafRoomRequestSelected PacketRequest.withRoom
  unfold PacketRequest.SameGrowthShape at hP ⊢
  exact hP

end Hilbert16.OwningSymbols
