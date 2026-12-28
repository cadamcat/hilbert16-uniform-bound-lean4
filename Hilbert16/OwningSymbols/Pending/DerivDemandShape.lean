import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.DerivAtlasDef
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.LeafRoomDemand
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SelectedLeafRoom
import Hilbert16.OwningSymbols.Tails
/-! # The derivative tail demand of requests of the same shape have the same shape -/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
  {g : Bool → LiftedFunction Tag (n + k)}

/-- The union of two requests of equal shapes has an equal shape. -/
private theorem derivDemandShape_unionReq {X X' Y Y' : PacketRequest m n k b}
    (hX : X.SameGrowthShape X') (hY : Y.SameGrowthShape Y') :
    (unionReq X Y).SameGrowthShape (unionReq X' Y') := by
  obtain ⟨h1, h2, h3, h4⟩ := hX
  obtain ⟨h5, h6, h7, h8⟩ := hY
  unfold PacketRequest.SameGrowthShape
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [unionReq]
    rw [h1, h5]
  · dsimp only [unionReq]
    rw [h2, h6]
  · dsimp only [unionReq]
    rw [h3, h7]
  · dsimp only [unionReq]
    rw [h4, h8]

/-- Adding the two roots keeps equal shapes equal. -/
private theorem derivDemandShape_tailRequested (p : Fin m) (π : Space p.val)
    {R R' : PacketRequest m n k b} (hs : R.SameGrowthShape R') :
    (tailRequested p π R).SameGrowthShape (tailRequested p π R') := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  unfold PacketRequest.SameGrowthShape
  refine ⟨?_, h2, h3, h4⟩
  dsimp only [tailRequested]
  rw [h1]

/-- The tail request of a derivative request has an equal shape when the request does. -/
private theorem derivDemandShape_derivTailRequest (V : PacketAtlas Tag F n b)
    (S : Fin m → PacketAtlas Tag F n b) (p : Fin m) (π : Space p.val)
    (slot : ComplexDerivativeSlot (n + k)) {R R' : PacketRequest m n k b}
    (hs : R.SameGrowthShape R') :
    (derivTailRequest V S p π slot R).SameGrowthShape (derivTailRequest V S p π slot R') := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  have hU : derivChildUses V S p R = derivChildUses V S p R' := by
    unfold derivChildUses
    rw [h3]
  unfold PacketRequest.SameGrowthShape
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [derivTailRequest]
    rw [h1, h3]
  · dsimp only [derivTailRequest]
    rw [h2, h3, hU]
  · dsimp only [derivTailRequest]
    rw [h3]
  · dsimp only [derivTailRequest]
    rw [h4]

/-- The request to a symbol of a derivative request has an equal shape when the request does. -/
private theorem derivDemandShape_derivSymbolRequest (V : PacketAtlas Tag F n b)
    (S : Fin m → PacketAtlas Tag F n b) (p : Fin m) (π : Space p.val) (q : Fin m)
    {R R' : PacketRequest m n k b} (hs : R.SameGrowthShape R') :
    (derivSymbolRequest V S p π q R).SameGrowthShape (derivSymbolRequest V S p π q R') := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  unfold PacketRequest.SameGrowthShape
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [derivSymbolRequest]
    rw [h1, h3]
  · dsimp only [derivSymbolRequest]
    rw [h2, h3]
  · dsimp only [derivSymbolRequest]
    rw [h3]
  · dsimp only [derivSymbolRequest]
    rw [h4]

/-- A left fold of unions over a fixed list keeps equal shapes equal. -/
private theorem derivDemandShape_foldr {ι : Type} (l : List ι) (f g : ι → PacketRequest m n k b)
    {B B' : PacketRequest m n k b} (hB : B.SameGrowthShape B')
    (hfg : ∀ i ∈ l, (f i).SameGrowthShape (g i)) :
    (l.foldr (fun i acc => unionReq (f i) acc) B).SameGrowthShape
      (l.foldr (fun i acc => unionReq (g i) acc) B') := by
  induction l with
  | nil => exact hB
  | cons i l ih =>
    rw [List.foldr_cons, List.foldr_cons]
    exact derivDemandShape_unionReq (hfg i (by simp)) (ih fun j hj => hfg j (by simp [hj]))

/-- The demand of one symbol at its request keeps equal shapes equal. -/
private theorem derivDemandShape_symbolDemandAt (T : PacketTailCore C D p π g)
    (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)
    (q : {q : Fin m // q ∈ bandsFrom p}) {R R' : PacketRequest m n k b}
    (hs : R.SameGrowthShape R') :
    (symbolDemandAt T slot σ R q).SameGrowthShape (symbolDemandAt T slot σ R' q) := by
  unfold symbolDemandAt
  exact (σ q.1 (mem_bandsFrom q.2)).demand_sameShape _ _
    _ _ (derivDemandShape_derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q.1 hs)

/-- The joined demands of the symbols keep equal shapes equal. -/
private theorem derivDemandShape_symbolDemands (T : PacketTailCore C D p π g)
    (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)
    {R R' : PacketRequest m n k b} (hs : R.SameGrowthShape R') :
    (symbolDemands T slot σ R).SameGrowthShape (symbolDemands T slot σ R') := by
  unfold symbolDemands
  exact derivDemandShape_foldr _ _ _ (derivDemandShape_tailRequested p π hs)
    (fun q _ => derivDemandShape_symbolDemandAt T slot σ q hs)

/-- The tail demand of a derivative request keeps equal shapes equal. -/
private theorem derivDemandShape_derivTailDemand (T : PacketTailCore C D p π g)
    (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)
    {R R' : PacketRequest m n k b} (hR : PrefixTailRequest p π R)
    (hR' : PrefixTailRequest p π R') (hs : R.SameGrowthShape R') :
    (derivTailDemand T slot σ R hR).SameGrowthShape (derivTailDemand T slot σ R' hR') := by
  unfold derivTailDemand
  exact T.demand_sameShape _ _ _ _
    (derivDemandShape_derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot hs)

/-- The demand of a derivative request keeps equal shapes equal. -/
private theorem derivDemandShape_derivDemand (T : PacketTailCore C D p π g)
    (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)
    {R R' : PacketRequest m n k b} (hR : PrefixTailRequest p π R)
    (hR' : PrefixTailRequest p π R') (hs : R.SameGrowthShape R') :
    (derivDemand T slot σ R hR).SameGrowthShape (derivDemand T slot σ R' hR') := by
  unfold derivDemand
  exact derivDemandShape_unionReq
    (derivDemandShape_unionReq (derivDemandShape_tailRequested p π hs)
      (derivDemandShape_derivTailDemand T slot σ hR hR' hs))
    (derivDemandShape_symbolDemands T slot σ hs)

/-- Replacing the ordinary room keeps the shape of a request. -/
private theorem derivDemandShape_withRoom {X X' : PacketRequest m n k b}
    (O O' : OrdinaryRoom n b) (h : X.SameGrowthShape X') :
    (X.withRoom O).SameGrowthShape (X'.withRoom O') := by
  unfold PacketRequest.SameGrowthShape at h ⊢
  exact h

/-- The derivative tail demand of requests of the same shape have the same shape. Source: 03-separation.tex:93–103; 04-calculus.tex:101–127,245–313. -/
theorem derivLeafDemand_sameShape (T : PacketTailCore C D p π g) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)
    {E E' : PacketRequest m n k b} (hE : PrefixTailRequest p π E) (hE' : PrefixTailRequest p π E')
    (hs : E.SameGrowthShape E') :
    (derivLeafDemand T slot σ E hE).SameGrowthShape (derivLeafDemand T slot σ E' hE') := by
  unfold derivLeafDemand leafRoomRequestSelected
  exact derivDemandShape_withRoom _ _ (derivDemandShape_derivDemand T slot σ hE hE' hs)

end Hilbert16.OwningSymbols
