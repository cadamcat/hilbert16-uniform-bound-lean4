import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.Pending.DisplayedUseOrigins
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # New item domains of a displayed preparation

Source: 03-separation.tex:91–98,132–147,1146–1162; 04-calculus.tex:46–77,315–354.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {b : Space n}
  (F : FlagSignature m k) (C : PacketCore Tag F n b) (γ : Space m)
  (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
  (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))

/-- A new output label charges its fixed domains to the caller label or parent transition. -/
theorem displayedOutputLabel_newItemDomain {R Q : PacketRequest m n k b}
    {x : Bool × PacketLabel m} {U : Set (ComplexSpace n)}
    (listed : x ∈ displayedOutputLabels F C γ scaleCoeff Q)
    (fresh : x ∉ displayedOutputLabels F C γ scaleCoeff R)
    (domain : U ∈ (displayedCore F C γ scaleCoeff scaleRep).labelDomains x) :
    PacketRequest.NewItemDomain (displayedCore F C γ scaleCoeff scaleRep) R Q U := by
  rcases displayedOutputLabel_origin F C γ scaleCoeff listed fresh with direct | transition
  · exact Or.inr (Or.inl ⟨x, direct.1, direct.2, domain⟩)
  · obtain ⟨t, ht, htnew, rfl⟩ := transition
    refine Or.inl ⟨t, ht, htnew, ?_⟩
    exact List.mem_append_right _ domain

/-- The domains of a newly generated main use are charged to a new caller item.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–77,315–354. -/
theorem displayedMainUse_newItemDomain (R R' : PacketRequest m n k b) {w : PacketDomainUse m}
    (hw : w ∈ displayedMainUses F C γ scaleCoeff R')
    (hwR : w ∉ displayedMainUses F C γ scaleCoeff R) {U : Set (ComplexSpace n)}
    (hU : U ∈ displayedMainUseDomains F C γ scaleCoeff scaleRep w) :
    PacketRequest.NewItemDomain (displayedCore F C γ scaleCoeff scaleRep) R R' U := by
  rcases displayedMainUse_origin F C γ scaleCoeff hw hwR with transition | explicitUse | label
  · obtain ⟨t, ht, htnew, fromT⟩ := transition
    exact Or.inl ⟨t, ht, htnew, List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨w, fromT, hU⟩)))⟩
  · exact Or.inr (Or.inr ⟨w, explicitUse.1, explicitUse.2, hU⟩)
  · obtain ⟨x, hx, hxnew, fromX⟩ := label
    exact Or.inr (Or.inl ⟨x, hx, hxnew, List.mem_append_right _
      (displayedGeneratedLabelDomains_of_use C γ scaleCoeff scaleRep fromX hU)⟩)

/-- A generated transition charges its base transition domains to the caller transition. -/
theorem displayedSourceTransition_newItemDomain {R Q : PacketRequest m n k b}
    {t : TransitionRequest m} {U : Set (ComplexSpace n)}
    (listed : t ∈ (displayedSourceRequest F C γ scaleCoeff scaleRep Q).transitions)
    (fresh : t ∉ (displayedSourceRequest F C γ scaleCoeff scaleRep R).transitions)
    (base : U ∈ ItemDomainLists.baseTransition C ItemDomainLists.empty t) :
    PacketRequest.NewItemDomain (displayedCore F C γ scaleCoeff scaleRep) R Q U := by
  rcases List.mem_append.mp listed with source | factors
  · rcases List.mem_append.mp source with original | deepened
    · refine Or.inl ⟨t, original, fun old => fresh (List.mem_append_left _ (List.mem_append_left _ old)), ?_⟩
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ base)))
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp deepened
      refine Or.inl ⟨s, hs, fun old => fresh (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem old))), ?_⟩
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ base)))
  · obtain ⟨s, hs, fromS⟩ := List.mem_flatMap.mp factors
    refine Or.inl ⟨s, hs, fun old => fresh (List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, old, fromS⟩)), ?_⟩
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, fromS, base⟩))))

private theorem displayedNewItem_of_sourceLabel {R Q : PacketRequest m n k b}
    {y : Bool × PacketLabel m} {U : Set (ComplexSpace n)}
    (listed : y ∈ displayedSourceLabels F C γ scaleCoeff Q)
    (fresh : y ∉ displayedSourceLabels F C γ scaleCoeff R)
    (domain : U ∈ C.labelDomains y) :
    PacketRequest.NewItemDomain (displayedCore F C γ scaleCoeff scaleRep) R Q U := by
  obtain ⟨x, hx, hxnew, rfl | factor⟩ := displayedSourceLabel_origin F C γ scaleCoeff listed fresh
  · apply displayedOutputLabel_newItemDomain F C γ scaleCoeff scaleRep hx hxnew
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ domain))))
  · apply displayedOutputLabel_newItemDomain F C γ scaleCoeff scaleRep hx hxnew
    exact List.mem_append_right _ (displayedGeneratedLabelDomains_of_factor C γ scaleCoeff scaleRep factor domain)

/-- The factor domain of a source use belongs to the domain list of its new caller item. -/
theorem displayedSourceUse_factorDomain_newItemDomain {R Q : PacketRequest m n k b}
    {u : PacketDomainUse m} {U : Set (ComplexSpace n)}
    (used : u ∈ displayedSourceUses F C γ scaleCoeff Q)
    (fresh : u ∉ displayedSourceUses F C γ scaleCoeff R)
    (base : U ∈ displayedFactorUseDomains F C γ scaleCoeff scaleRep u) :
    PacketRequest.NewItemDomain (displayedCore F C γ scaleCoeff scaleRep) R Q U := by
  rcases displayedSourceUse_origin F C γ scaleCoeff used fresh with main | labels | occurrences
  · exact displayedMainUse_newItemDomain F C γ scaleCoeff scaleRep R Q main.1 main.2
      (List.mem_append_left _ base)
  · obtain ⟨x, hx, hxnew, factor⟩ := labels
    apply displayedOutputLabel_newItemDomain F C γ scaleCoeff scaleRep hx hxnew
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨u, factor, base⟩)))
  · obtain ⟨v, hv, hvnew, factor⟩ := occurrences
    exact displayedMainUse_newItemDomain F C γ scaleCoeff scaleRep R Q hv hvnew
      (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨u, factor, base⟩)))

/-- A domain that the base core lists for an item the displayed preparation of a later request adds is
listed on the displayed core for an item the later request adds.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,315–354. -/
theorem displayedSource_newItemDomains :
    ∀ R R' : PacketRequest m n k b, R.Refines R' → ∀ U : Set (ComplexSpace n),
      PacketRequest.NewItemDomain C (displayedSourceRequest F C γ scaleCoeff scaleRep R)
          (displayedSourceRequest F C γ scaleCoeff scaleRep R') U →
        PacketRequest.NewItemDomain (displayedCore F C γ scaleCoeff scaleRep) R R' U := by
  intro R R' _ U hU
  rcases hU with ⟨t, ht, htnew, domain⟩ | ⟨x, hx, hxnew, domain⟩ | ⟨u, hu, hunew, domain⟩
  · exact displayedSourceTransition_newItemDomain F C γ scaleCoeff scaleRep ht htnew
      (List.mem_append_left _ (List.mem_append_right _ domain))
  · exact displayedNewItem_of_sourceLabel F C γ scaleCoeff scaleRep hx hxnew domain
  · exact displayedSourceUse_factorDomain_newItemDomain F C γ scaleCoeff scaleRep hu hunew
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ domain)))

/-- Generated item domains have caller provenance even when the two requests
are not comparable. Only membership of their finite items is used.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–77,315–354. -/
theorem displayedSource_generatedItemDomains
    (R R' : PacketRequest m n k b) (U : Set (ComplexSpace n))
    (hU : PacketRequest.NewItemDomain C
      (displayedSourceRequest F C γ scaleCoeff scaleRep R)
      (displayedSourceRequest F C γ scaleCoeff scaleRep R') U) :
    PacketRequest.NewItemDomain (displayedCore F C γ scaleCoeff scaleRep) R R' U := by
  rcases hU with ⟨t, ht, htnew, domain⟩ | ⟨x, hx, hxnew, domain⟩ | ⟨u, hu, hunew, domain⟩
  · exact displayedSourceTransition_newItemDomain F C γ scaleCoeff scaleRep ht htnew
      (List.mem_append_left _ (List.mem_append_right _ domain))
  · exact displayedNewItem_of_sourceLabel F C γ scaleCoeff scaleRep hx hxnew domain
  · exact displayedSourceUse_factorDomain_newItemDomain F C γ scaleCoeff scaleRep hu hunew
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ domain)))

#print axioms displayedMainUse_newItemDomain
#print axioms displayedSource_generatedItemDomains

end Hilbert16.ExponentialMonomial
