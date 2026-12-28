import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedSourceNewItemDomains
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.TaylorChildren
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorTree
import Hilbert16.IndependentDerivatives.Pending.BaseItemBudget
import Hilbert16.IndependentDerivatives.Pending.BaseItemNhds
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Context domain pullbacks through displayed monomial preparation

Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,315–354.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Keep the generating tree and install the complete domains of a possibly
different context solely in its item-list fields. -/
private def domainReaderCore (C M : PacketCore Tag F n b) (Y : ItemDomainLists m n b) :
    PacketCore Tag F n b :=
  { C with
    transitionDomains := Y.baseTransition M
    labelDomains := Y.baseLabel M
    useDomains := Y.baseUse M
    transitionDomains_nhds := (Y.base_nhds M).1
    labelDomains_nhds := (Y.base_nhds M).2.1
    useDomains_nhds := (Y.base_nhds M).2.2
    transitionDomains_budget := Y.baseTransition_budget M
    transitionDomains_open := Y.baseTransition_open M
    labelDomains_open := Y.baseLabel_open M
    useDomains_open := Y.baseUse_open M }

private theorem reader_labelTerms (C M : PacketCore Tag F n b)
    (Y : ItemDomainLists m n b) (γ : Space m) (sign : Bool) :
    ∀ (d : ℕ) (hd : d ≤ m) (α : Space d),
      labelTerms (domainReaderCore C M Y) γ sign d hd α = labelTerms C γ sign d hd α := by
  intro d
  induction d with
  | zero => intros; rfl
  | succ d ih =>
    intro hd α
    simp only [labelTerms, ih]
    rfl

private theorem reader_sourceTerms (C M : PacketCore Tag F n b)
    (Y : ItemDomainLists m n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (sign : Bool) (j : Fin m) (α : Space j.val) (N : ℝ) :
    (sourcePrefixTruncation (displayedPacketTree F (domainReaderCore C M Y) γ scaleCoeff)
      sign j α N).terms =
    (sourcePrefixTruncation (displayedPacketTree F C γ scaleCoeff) sign j α N).terms := by
  have hc : (displayedPacketTree F (domainReaderCore C M Y) γ scaleCoeff).children sign j α =
      (displayedPacketTree F C γ scaleCoeff).children sign j α := by
    simp only [displayedPacketTree, taylorTree, taylorChildren, childTermsAt,
      prefixTerms, reader_labelTerms] <;> rfl
  apply Finset.ext
  intro a
  rw [(sourcePrefixTruncation _ sign j α N).exact_terms,
    (sourcePrefixTruncation _ sign j α N).exact_terms]
  change (a ∈ _ ∧ a < max 0 N + 1) ↔ (a ∈ _ ∧ a < max 0 N + 1)
  rw [hc]

private def coreDomainLists (C : PacketCore Tag F n b) : ItemDomainLists m n b where
  transition := C.transitionDomains
  label := C.labelDomains
  use := C.useDomains
  transition_nhds := C.transitionDomains_nhds
  label_nhds := C.labelDomains_nhds
  use_nhds := C.useDomains_nhds
  transition_budget := C.transitionDomains_budget
  transition_open := C.transitionDomains_open
  label_open := C.labelDomains_open
  use_open := C.useDomains_open

/-- Fixed finite payload domains on an arbitrary context pull back through
the displayed monomial's actual source preparation. The generating tree and
the context reading the domains may differ. Lists are chosen before either
request and before their numerical side-weight raises.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,315–354. -/
theorem frameMonomialPreparation_domains_exists
    (C M : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (Y : ItemDomainLists m n b) :
    ∃ Z : ItemDomainLists m n b,
      ∀ (K L : PacketRequest m n k b) (w w' : ℝ) (U : Set (ComplexSpace n)),
        PacketRequest.NewBaseItemDomain M Y
          (displayedSourceRequest F C γ scaleCoeff scaleRep (K.raiseSideWeight w))
          (displayedSourceRequest F C γ scaleCoeff scaleRep (L.raiseSideWeight w')) U →
        PacketRequest.NewBaseItemDomain M Z K L U := by
  let E := domainReaderCore C M Y
  let B := displayedCore F E γ scaleCoeff scaleRep
  refine ⟨coreDomainLists B, ?_⟩
  intro K L w w' U hU
  have hdepth : ∀ t : TransitionRequest m,
      displayedTransitionDepth E γ t = displayedTransitionDepth C γ t := by
    intro t
    simp only [E, displayedTransitionDepth, displayedTerms, reader_labelTerms] <;> rfl
  have htrans : ∀ R : PacketRequest m n k b,
      displayedSourceTransitions E γ R = displayedSourceTransitions C γ R := by
    intro R
    simp only [displayedSourceTransitions, hdepth]
  have hfactors : displayedFactorTransitions E γ = displayedFactorTransitions C γ := by
    funext t
    simp only [displayedFactorTransitions, hdepth]
    simp only [E, displayedTerms, reader_labelTerms] <;> rfl
  have htransition : ∀ t : TransitionRequest m,
      transitionUses F E γ scaleCoeff t = transitionUses F C γ scaleCoeff t := by
    intro t
    simp only [E, transitionUses, reader_sourceTerms]
  have hbackground : ∀ t : TransitionRequest m,
      backgroundTransitionUses E γ t = backgroundTransitionUses C γ t := by
    intro t
    simp only [E, backgroundTransitionUses, displayedTerms, reader_labelTerms] <;> rfl
  have hbase : ∀ R : PacketRequest m n k b,
      displayedBaseUses F E γ scaleCoeff R = displayedBaseUses F C γ scaleCoeff R := by
    intro R
    simp only [displayedBaseUses, htrans, funext htransition, funext hbackground]
  have hmain : ∀ R : PacketRequest m n k b,
      displayedMainUses F E γ scaleCoeff R = displayedMainUses F C γ scaleCoeff R := by
    intro R
    simp only [displayedMainUses, hbase]
  have houtput : ∀ R : PacketRequest m n k b,
      displayedOutputLabels F E γ scaleCoeff R = displayedOutputLabels F C γ scaleCoeff R :=
    fun _ => rfl
  have hnative : displayedNativeFactorLabels E γ = displayedNativeFactorLabels C γ := by
    funext x
    simp only [E, displayedNativeFactorLabels, displayedTerms, reader_labelTerms]
  have hlabels : ∀ R : PacketRequest m n k b,
      displayedSourceLabels F E γ scaleCoeff R = displayedSourceLabels F C γ scaleCoeff R := by
    intro R
    simp only [displayedSourceLabels, houtput, hnative]
  have hfactor : ∀ x : Bool × PacketLabel m,
      taylorFactorUses E γ x = taylorFactorUses C γ x := by
    intro x
    simp only [E, taylorFactorUses, reader_labelTerms]
  have hfactorAt : taylorFactorUsesAt E γ = taylorFactorUsesAt C γ := by
    funext u
    simp only [taylorFactorUsesAt, hfactor]
  have hterminal : terminalBackgroundUses E = terminalBackgroundUses C := rfl
  have huses : ∀ R : PacketRequest m n k b,
      displayedSourceUses F E γ scaleCoeff R = displayedSourceUses F C γ scaleCoeff R := by
    intro R
    simp only [displayedSourceUses, taylorFactorSources, houtput, hmain,
      funext hfactor, hfactorAt, hterminal]
  have hitems : ∀ R : PacketRequest m n k b,
      (displayedSourceRequest F E γ scaleCoeff scaleRep R).labels =
        (displayedSourceRequest F C γ scaleCoeff scaleRep R).labels ∧
      (displayedSourceRequest F E γ scaleCoeff scaleRep R).domainUses =
        (displayedSourceRequest F C γ scaleCoeff scaleRep R).domainUses ∧
      (displayedSourceRequest F E γ scaleCoeff scaleRep R).transitions =
        (displayedSourceRequest F C γ scaleCoeff scaleRep R).transitions :=
    fun R => ⟨hlabels R, huses R, congrArg₂ List.append (htrans R)
      (congrArg (fun f => R.transitions.flatMap f) hfactors)⟩
  have hraw : PacketRequest.NewItemDomain E
      (displayedSourceRequest F C γ scaleCoeff scaleRep K)
      (displayedSourceRequest F C γ scaleCoeff scaleRep L) U := hU
  have hE : PacketRequest.NewItemDomain E
      (displayedSourceRequest F E γ scaleCoeff scaleRep K)
      (displayedSourceRequest F E γ scaleCoeff scaleRep L) U := by
    simpa only [PacketRequest.NewItemDomain,
      (hitems K).1, (hitems K).2.1, (hitems K).2.2,
      (hitems L).1, (hitems L).2.1, (hitems L).2.2] using hraw
  have hB := displayedSource_generatedItemDomains F E γ scaleCoeff scaleRep K L U hE
  rcases hB with ⟨t, ht, hn, hU⟩ | ⟨x, hx, hn, hU⟩ | ⟨u, hu, hn, hU⟩
  · exact Or.inl ⟨t, ht, hn, List.mem_append_right _ hU⟩
  · exact Or.inr (Or.inl ⟨x, hx, hn, List.mem_append_right _ hU⟩)
  · exact Or.inr (Or.inr ⟨u, hu, hn, List.mem_append_right _ hU⟩)

#print axioms frameMonomialPreparation_domains_exists

end Hilbert16.FramePolynomial
