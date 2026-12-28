import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Pending.BaseItemBudget
import Hilbert16.IndependentDerivatives.Pending.BaseItemNhds
/-! # Enlarging item lists by complete context payloads

Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Define Y by appending each complete C/X base list to the original X₀ list.
Use base_nhds, baseTransition_budget and the three base-list openness lemmas
for its fields; split append membership for neighbourhoods and openness.
For both charge clauses keep the same new item; old payloads embed on the
left and complete C/X payloads on the right of the corresponding Y list.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127. -/
/-- One finite enlargement preserves the original assignment and the complete
context payloads. It is chosen before the two requests; neither core changes.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127. -/
theorem frameContextPayloadLists_exists
    (C E : PacketCore Tag F n b) (X₀ X : ItemDomainLists m n b) :
    ∃ Y : ItemDomainLists m n b,
      Y.transition = (fun t => X₀.transition t ++ X.baseTransition C t) ∧
      Y.label = (fun x => X₀.label x ++ X.baseLabel C x) ∧
      Y.use = (fun u => X₀.use u ++ X.baseUse C u) ∧
      (∀ (K L : PacketRequest m n k b) (U : Set (ComplexSpace n)),
        PacketRequest.NewBaseItemDomain E X₀ K L U →
          PacketRequest.NewBaseItemDomain E Y K L U) ∧
      ∀ (K L : PacketRequest m n k b) (U : Set (ComplexSpace n)),
        PacketRequest.NewBaseItemDomain C X K L U →
          PacketRequest.NewBaseItemDomain E Y K L U := by
  let Y : ItemDomainLists m n b := {
    transition := fun t => X₀.transition t ++ X.baseTransition C t
    label := fun x => X₀.label x ++ X.baseLabel C x
    use := fun u => X₀.use u ++ X.baseUse C u
    transition_nhds := fun t U hU => by
      simp only [List.mem_append] at hU
      rcases hU with h1 | h2
      · exact X₀.transition_nhds t U h1
      · exact (ItemDomainLists.base_nhds C X).1 t U h2
    label_nhds := fun x U hU => by
      simp only [List.mem_append] at hU
      rcases hU with h1 | h2
      · exact X₀.label_nhds x U h1
      · exact (ItemDomainLists.base_nhds C X).2.1 x U h2
    use_nhds := fun u U hU => by
      simp only [List.mem_append] at hU
      rcases hU with h1 | h2
      · exact X₀.use_nhds u U h1
      · exact (ItemDomainLists.base_nhds C X).2.2 u U h2
    transition_budget := fun t B U hB hU => by
      simp only [List.mem_append] at hU ⊢
      rcases hU with h1 | h2
      · exact Or.inl (X₀.transition_budget t B U hB h1)
      · exact Or.inr (ItemDomainLists.baseTransition_budget C X t B U hB h2)
    transition_open := fun t U hU => by
      simp only [List.mem_append] at hU
      rcases hU with h1 | h2
      · exact X₀.transition_open t U h1
      · exact ItemDomainLists.baseTransition_open C X t U h2
    label_open := fun x U hU => by
      simp only [List.mem_append] at hU
      rcases hU with h1 | h2
      · exact X₀.label_open x U h1
      · exact ItemDomainLists.baseLabel_open C X x U h2
    use_open := fun u U hU => by
      simp only [List.mem_append] at hU
      rcases hU with h1 | h2
      · exact X₀.use_open u U h1
      · exact ItemDomainLists.baseUse_open C X u U h2
  }
  refine ⟨Y, rfl, rfl, rfl, fun K L U hold => ?_, fun K L U hctx => ?_⟩
  · unfold PacketRequest.NewBaseItemDomain at hold ⊢
    rcases hold with ⟨t, htL, htK, htU⟩ | ⟨x, hxL, hxK, hxU⟩ | ⟨u, huL, huK, huU⟩
    · refine Or.inl ⟨t, htL, htK, ?_⟩
      dsimp only [Y]
      simp only [ItemDomainLists.baseTransition, List.mem_append] at htU ⊢
      rcases htU with (hW | hD) | hX
      · exact Or.inl (Or.inl hW)
      · exact Or.inl (Or.inr hD)
      · exact Or.inr (Or.inl hX)
    · refine Or.inr (Or.inl ⟨x, hxL, hxK, ?_⟩)
      dsimp only [Y]
      simp only [ItemDomainLists.baseLabel, List.mem_append] at hxU ⊢
      rcases hxU with (hT | hD) | hX
      · exact Or.inl (Or.inl hT)
      · exact Or.inl (Or.inr hD)
      · exact Or.inr (Or.inl hX)
    · refine Or.inr (Or.inr ⟨u, huL, huK, ?_⟩)
      dsimp only [Y]
      simp only [ItemDomainLists.baseUse, List.mem_append] at huU ⊢
      rcases huU with (hT | hD) | hX
      · exact Or.inl (Or.inl hT)
      · exact Or.inl (Or.inr hD)
      · exact Or.inr (Or.inl hX)
  · unfold PacketRequest.NewBaseItemDomain at hctx ⊢
    rcases hctx with ⟨t, htL, htK, htU⟩ | ⟨x, hxL, hxK, hxU⟩ | ⟨u, huL, huK, huU⟩
    · refine Or.inl ⟨t, htL, htK, ?_⟩
      dsimp only [Y]
      simp only [ItemDomainLists.baseTransition, List.mem_append] at htU ⊢
      exact Or.inr (Or.inr htU)
    · refine Or.inr (Or.inl ⟨x, hxL, hxK, ?_⟩)
      dsimp only [Y]
      simp only [ItemDomainLists.baseLabel, List.mem_append] at hxU ⊢
      exact Or.inr (Or.inr hxU)
    · refine Or.inr (Or.inr ⟨u, huL, huK, ?_⟩)
      dsimp only [Y]
      simp only [ItemDomainLists.baseUse, List.mem_append] at huU ⊢
      exact Or.inr (Or.inr huU)

end Hilbert16.FramePolynomial
