import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.Pending.LeafRoomMono
import Hilbert16.OwningSymbols.Pending.TailRequestedMono
import Hilbert16.OwningSymbols.Pending.UnionReqMono
import Hilbert16.OwningSymbols.ProductAtlasDef
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SelectedLeafRoom
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.RawProductTree
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# The demand of a product tail is monotone in the request

Source: 04-calculus.tex:157–158,280–303; 03-separation.tex:91–112.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π π' : Space p.val}
  {g h : Bool → LiftedFunction Tag (n + k)}

/-- The factor transition labels are monotone in the transitions of the request. -/
private theorem factorTransitionLabels_subset {V₁ V₂ : PacketAtlas Tag F n b} {left : Bool}
    {L R : PacketRequest m n k b} (h : ∀ t ∈ L.transitions, t ∈ R.transitions) :
    factorTransitionLabels V₁ V₂ left L ⊆ factorTransitionLabels V₁ V₂ left R := by
  intro x hx
  simp only [factorTransitionLabels, List.mem_toFinset] at hx ⊢
  rw [List.mem_flatMap] at hx ⊢
  obtain ⟨t, ht, hx⟩ := hx
  exact ⟨t, h t ht, hx⟩

/-- The factor transition uses are monotone in the transitions of the request. -/
private theorem factorTransitionUses_subset {V₁ V₂ : PacketAtlas Tag F n b} {left : Bool}
    {L R : PacketRequest m n k b} (h : ∀ t ∈ L.transitions, t ∈ R.transitions) :
    factorTransitionUses V₁ V₂ left L ⊆ factorTransitionUses V₁ V₂ left R := by
  intro u hu
  simp only [factorTransitionUses, List.mem_append] at hu ⊢
  rcases hu with hu | hu
  · refine Or.inl ?_
    rw [List.mem_flatMap] at hu ⊢
    obtain ⟨t, ht, hu⟩ := hu
    refine ⟨t, h t ht, ?_⟩
    rw [List.mem_flatMap] at hu ⊢
    obtain ⟨a, ha, hu⟩ := hu
    exact ⟨a, ha, hu⟩
  · refine Or.inr ?_
    rw [List.mem_flatMap] at hu ⊢
    obtain ⟨t, ht, hu⟩ := hu
    refine ⟨t, h t ht, ?_⟩
    rw [List.mem_flatMap] at hu ⊢
    obtain ⟨q, hq, hu⟩ := hu
    exact ⟨q, hq, hu⟩

/-- The factor request is monotone in the request. Only the labels, the uses and the
transitions change; each is built from the corresponding field of the request, so
membership passes along the refinement. -/
private theorem factorRequest_mono {V₁ V₂ : PacketAtlas Tag F n b} {left : Bool}
    {L R : PacketRequest m n k b} (hLR : L.Refines R) :
    (factorRequest V₁ V₂ left L).Refines (factorRequest V₁ V₂ left R) := by
  rcases hLR with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.biUnion_subset_biUnion_of_subset_left _ h1
  · simpa only [factorRequest] using h2
  · simpa only [factorRequest] using h3
  · simp only [factorRequest]
    intro u hu
    rw [List.mem_append] at hu ⊢
    rcases hu with hu | hu
    · refine Or.inl ?_
      rw [List.mem_flatMap] at hu ⊢
      obtain ⟨a, ha, hu⟩ := hu
      exact ⟨a, h4 a ha, hu⟩
    · refine Or.inr ?_
      exact factorTransitionUses_subset h7 hu
  · simpa only [factorRequest] using h5
  · simpa only [factorRequest] using h6
  · simp only [factorRequest]
    intro t ht
    rw [List.mem_flatMap] at ht ⊢
    obtain ⟨a, ha, ht⟩ := ht
    exact ⟨a, h7 a ha, ht⟩
  · simpa only [factorRequest] using h8
  · simpa only [factorRequest] using h9
  · simpa only [factorRequest] using h10
  · simpa only [factorRequest] using h11
  · simpa only [factorRequest] using h12
  · simpa only [factorRequest] using h13
  · simpa only [factorRequest] using h14

/-- The selected factor labels grow under refinement of the output request. -/
theorem productCutLabels_mono (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π' h)
    {L R : PacketRequest m n k b} (hLR : L.Refines R) :
    productCutLabels T₁ T₂ L ⊆ productCutLabels T₁ T₂ R := by
  classical
  have onSide (side : Bool) (ρ : Space p.val) :
      factorCutLabels T₁.atlas T₂.atlas side p ρ L ⊆ factorCutLabels T₁.atlas T₂.atlas side p ρ R := by
    unfold factorCutLabels tailRequested
    exact Finset.union_subset_union
      (Finset.union_subset_union (Finset.biUnion_subset_biUnion_of_subset_left _ hLR.1)
        (factorTransitionLabels_subset hLR.2.2.2.2.2.2.1)) Finset.Subset.rfl
  exact Finset.union_subset_union (onSide true π) (onSide false π')

/- Proof sketch. The selected labels are the union of the two concrete
requested factor-label sets; productCutLabels_mono follows from the existing
factorRequest_mono and tailRequested_mono. The full productDemand remains
monotone by the two demand_mono fields and unionReq_mono. Apply
leafRoomRequestSelected_mono to both inclusions.
Source: 04-calculus.tex:157–158,280–303; 03-separation.tex:91–112. -/
/-- The demand of a product tail is monotone in the request.
Source: 04-calculus.tex:157–158,280–303; 03-separation.tex:91–112. -/
theorem productLeafDemand_mono (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π' h)
    (hN₁ : NormalAtlas p π T₁.atlas) (hN₂ : NormalAtlas p π' T₂.atlas)
    {L R : PacketRequest m n k b} (hL : PrefixTailRequest p (π + π') L)
    (hR : PrefixTailRequest p (π + π') R) (hLR : L.Refines R) :
    (productLeafDemand T₁ T₂ hN₁ hN₂ L hL).Refines (productLeafDemand T₁ T₂ hN₁ hN₂ R hR) := by
  unfold productLeafDemand
  refine leafRoomRequestSelected_mono _ ?_ ?_
  · exact productCutLabels_mono T₁ T₂ hLR
  unfold productDemand
  refine unionReq_mono (unionReq_mono (tailRequested_mono p (π + π') hLR) ?_) ?_
  · exact T₁.demand_mono _ _ _ _ (factorRequest_mono hLR)
  · exact T₂.demand_mono _ _ _ _ (factorRequest_mono hLR)

end Hilbert16.OwningSymbols
