import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.Pending.LeafRoomMono
import Hilbert16.OwningSymbols.Pending.TailRequestedMono
import Hilbert16.OwningSymbols.Pending.UnionReqMono
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SelectedLeafRoom
import Hilbert16.OwningSymbols.SumAtlasDef
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.OwningSymbols.Tails
/-!
# The demand of a sum tail is monotone in the request

Source: 04-calculus.tex:157–158,280–303; 03-separation.tex:91–112.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
  {g h : Bool → LiftedFunction Tag (n + k)}

/- Proof sketch. The room cut selects the output labels and the finite child indices,
which are monotone in the labels and transition list. The full sumDemand is monotone by
summandRequest_mono, the two demand_mono fields, tailRequested_mono and
unionReq_mono. Apply leafRoomRequestSelected_mono to those two inclusions.
Source: 04-calculus.tex:157–158,280–303; 03-separation.tex:91–112. -/
private theorem summandChildLabels_mono (V₁ V₂ : PacketAtlas Tag F n b)
    {L R : PacketRequest m n k b} (hTr : ∀ t ∈ L.transitions, t ∈ R.transitions) :
    summandChildLabels V₁ V₂ L ⊆ summandChildLabels V₁ V₂ R := by
  intro x hx
  simp only [summandChildLabels, List.mem_toFinset] at hx ⊢
  obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hx
  exact List.mem_flatMap_of_mem (hTr t ht) hx

private theorem summandChildUses_mono_aux (V₁ V₂ : PacketAtlas Tag F n b)
    {L R : PacketRequest m n k b} (hTr : ∀ t ∈ L.transitions, t ∈ R.transitions) :
    ∀ u ∈ summandChildUses V₁ V₂ L, u ∈ summandChildUses V₁ V₂ R := by
  intro u hu
  simp only [summandChildUses, List.mem_flatMap] at hu ⊢
  obtain ⟨t, ht, hu⟩ := hu
  exact ⟨t, hTr t ht, hu⟩

private theorem summandTransitions_mono_aux (V₁ V₂ : PacketAtlas Tag F n b)
    {L R : PacketRequest m n k b} (hTr : ∀ t ∈ L.transitions, t ∈ R.transitions) :
    ∀ t ∈ (summandRequest V₁ V₂ L).transitions, t ∈ (summandRequest V₁ V₂ R).transitions := by
  intro t ht
  simp only [summandRequest, List.mem_map] at ht ⊢
  obtain ⟨t₀, ht₀, rfl⟩ := ht
  exact ⟨t₀, hTr t₀ ht₀, rfl⟩

/-- The summand request is monotone in the request: it adds the child fringe uses of the
transitions, and maps the transitions by a budget rule that depends on each transition only. -/
theorem summandRequest_mono (V₁ V₂ : PacketAtlas Tag F n b)
    {L R : PacketRequest m n k b} (hLR : L.Refines R) :
    (summandRequest V₁ V₂ L).Refines (summandRequest V₁ V₂ R) := by
  obtain ⟨hLabels, hJoins, hDerivs, hUses, hSide, hEps, hTrans, hNorms, hJet, hTaylor, hBack,
    hSmall, hLarge, hReq⟩ := hLR
  refine ⟨hLabels, hJoins, hDerivs, ?_, hSide, hEps, summandTransitions_mono_aux V₁ V₂ hTrans, hNorms,
    hJet, hTaylor, hBack, hSmall, hLarge, hReq⟩
  · intro u hu
    simp only [summandRequest, List.mem_append] at hu ⊢
    rcases hu with hu | hu
    · exact Or.inl (hUses u hu)
    · exact Or.inr (summandChildUses_mono_aux V₁ V₂ hTrans u hu)

/-- The selected ordinary room indices grow with the labels and transition list.
Source: 04-calculus.tex:157–158,280–303. -/
theorem sumCutLabels_mono (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π h)
    {L R : PacketRequest m n k b} (hLR : L.Refines R) :
    sumCutLabels T₁ T₂ L ⊆ sumCutLabels T₁ T₂ R :=
  Finset.union_subset_union hLR.1 (summandChildLabels_mono T₁.atlas T₂.atlas hLR.2.2.2.2.2.2.1)

/-- The demand of a sum tail is monotone in the request.
Source: 04-calculus.tex:157–158,280–303; 03-separation.tex:91–112. -/
theorem sumLeafDemand_mono (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π h)
    {L R : PacketRequest m n k b} (hL : PrefixTailRequest p π L) (hR : PrefixTailRequest p π R)
    (hLR : L.Refines R) : (sumLeafDemand T₁ T₂ L hL).Refines (sumLeafDemand T₁ T₂ R hR) := by
  unfold sumLeafDemand
  refine leafRoomRequestSelected_mono _ (sumCutLabels_mono T₁ T₂ hLR) ?_
  unfold sumDemand
  refine unionReq_mono (unionReq_mono (tailRequested_mono p π hLR) ?_) ?_
  · unfold firstSummandDemand
    exact T₁.demand_mono _ _ _ _ (summandRequest_mono T₁.atlas T₂.atlas hLR)
  · unfold secondSummandDemand
    exact T₂.demand_mono _ _ _ _ (summandRequest_mono T₁.atlas T₂.atlas hLR)

end Hilbert16.OwningSymbols
