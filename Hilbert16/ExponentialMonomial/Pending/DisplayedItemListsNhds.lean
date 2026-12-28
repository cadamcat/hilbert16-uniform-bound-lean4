import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.SolvedBackgroundDomains
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.PacketCalculus.CanonicalRoom
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.Retest.FormalArray
/-! # The item lists of the displayed core are neighbourhoods of the germ -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open scoped Topology

variable {m n k : ℕ} {b : Space n}

/-- A list of ordinary domains all of whose sets are neighbourhoods of the germ point. -/
private abbrev GermNhdsList (b : Space n) (L : List (Set (ComplexSpace n))) : Prop :=
  ∀ U ∈ L, U ∈ 𝓝 (fun j => (b j : ℂ))

private theorem germNhdsList_nil : GermNhdsList b [] := by
  intro U hU
  cases hU

private theorem germNhdsList_append {L L' : List (Set (ComplexSpace n))}
    (h : GermNhdsList b L) (h' : GermNhdsList b L') : GermNhdsList b (L ++ L') := by
  intro U hU
  rcases List.mem_append.mp hU with hU | hU
  · exact h U hU
  · exact h' U hU

private theorem germNhdsList_flatMap {α : Type} (l : List α)
    (f : α → List (Set (ComplexSpace n))) (h : ∀ a ∈ l, GermNhdsList b (f a)) :
    GermNhdsList b (l.flatMap f) := by
  intro U hU
  obtain ⟨a, ha, hU⟩ := List.mem_flatMap.mp hU
  exact h a ha U hU

private theorem germNhdsList_singleton {U : Set (ComplexSpace n)}
    (hU : U ∈ 𝓝 (fun j => (b j : ℂ))) : GermNhdsList b [U] := by
  intro V hV
  rw [List.mem_singleton.mp hV]
  exact hU

/-- The domain of an ordinary coefficient is an open neighbourhood of the germ point. -/
private theorem ordinaryCoefficient_domain_nhds {c : ComplexOrdinaryGerm b}
    (K : OrdinaryCoefficient n b c) : K.domain ∈ 𝓝 (fun j => (b j : ℂ)) :=
  K.domain_open.mem_nhds K.contains_germ

private theorem transitionWindowDomains_nhds {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (t : TransitionRequest m) :
    GermNhdsList b (PacketRequest.transitionWindowDomains C t) := by
  intro U hU
  unfold PacketRequest.transitionWindowDomains at hU
  split_ifs at hU with h
  · obtain ⟨sign, α, hα, a, -, -, rfl⟩ :=
      (Set.Finite.mem_toFinset h).mp (Finset.mem_toList.mp hU)
    exact ordinaryCoefficient_domain_nhds _
  · cases hU

private theorem labelTerminalDomains_nhds {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (x : Bool × PacketLabel m) :
    GermNhdsList b (PacketRequest.labelTerminalDomains C x) := by
  intro U hU
  unfold PacketRequest.labelTerminalDomains at hU
  split_ifs at hU with h
  · rw [List.mem_singleton.mp hU]
    exact ordinaryCoefficient_domain_nhds _
  · cases hU

private theorem baseTransition_nhds {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (t : TransitionRequest m) :
    GermNhdsList b (ItemDomainLists.baseTransition C ItemDomainLists.empty t) := by
  unfold ItemDomainLists.baseTransition
  refine germNhdsList_append (germNhdsList_append (transitionWindowDomains_nhds C t) ?_)
    germNhdsList_nil
  intro U hU
  exact C.transitionDomains_nhds t U hU

private theorem baseLabel_nhds {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (x : Bool × PacketLabel m) :
    GermNhdsList b (ItemDomainLists.baseLabel C ItemDomainLists.empty x) := by
  unfold ItemDomainLists.baseLabel
  refine germNhdsList_append (germNhdsList_append (labelTerminalDomains_nhds C x) ?_)
    germNhdsList_nil
  intro U hU
  exact C.labelDomains_nhds x U hU

private theorem baseUse_nhds {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (u : PacketDomainUse m) :
    GermNhdsList b (ItemDomainLists.baseUse C ItemDomainLists.empty u) := by
  unfold ItemDomainLists.baseUse
  refine germNhdsList_append
    (germNhdsList_append (labelTerminalDomains_nhds C (u.sign, u.label)) ?_) germNhdsList_nil
  intro U hU
  exact C.useDomains_nhds u U hU

private theorem displayedUseBall_nhds {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (u : PacketDomainUse m) :
    displayedUseBall F C γ scaleCoeff scaleRep u ∈ 𝓝 (fun j => (b j : ℂ)) := by
  unfold displayedUseBall displayedUseRadius
  exact Metric.ball_mem_nhds _ (div_pos (canonicalRadius_pos
    (displayedTerminalUseDomain_open F C γ scaleCoeff scaleRep u)
    (contains_germ_displayedTerminalUseDomain F C γ scaleCoeff scaleRep u)) (by norm_num))

private theorem displayedFactorUseDomains_nhds {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (w : PacketDomainUse m) :
    GermNhdsList b (displayedFactorUseDomains F C γ scaleCoeff scaleRep w) := by
  unfold displayedFactorUseDomains
  exact germNhdsList_append (baseUse_nhds C w)
    (germNhdsList_singleton (displayedUseBall_nhds C γ scaleCoeff scaleRep w))

private theorem displayedMainUseDomains_nhds {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (v : PacketDomainUse m) :
    GermNhdsList b (displayedMainUseDomains F C γ scaleCoeff scaleRep v) := by
  unfold displayedMainUseDomains
  refine germNhdsList_append (displayedFactorUseDomains_nhds C γ scaleCoeff scaleRep v) ?_
  refine germNhdsList_append (germNhdsList_flatMap _ _
    (fun w _ => displayedFactorUseDomains_nhds C γ scaleCoeff scaleRep w)) ?_
  split_ifs
  · exact baseLabel_nhds C (v.sign, v.label)
  · exact germNhdsList_nil

/-- The domains of the fixed native factors and main band use are neighbourhoods of the ordinary germ. -/
theorem displayedGeneratedLabelDomains_nhds {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (x : Bool × PacketLabel m) (U : Set (ComplexSpace n))
    (listed : U ∈ displayedGeneratedLabelDomains C γ scaleCoeff scaleRep x) : U ∈ 𝓝 (fun j => (b j : ℂ)) := by
  rcases List.mem_append.mp listed with factor | occurrence
  · obtain ⟨y, _, domain⟩ := List.mem_flatMap.mp factor
    exact C.labelDomains_nhds y U domain
  · obtain ⟨u, _, domain⟩ := List.mem_flatMap.mp occurrence
    exact displayedMainUseDomains_nhds C γ scaleCoeff scaleRep u U domain

private theorem displayedLabelLists_nhds {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (x : Bool × PacketLabel m) :
    GermNhdsList b (displayedLabelLists F C γ scaleCoeff scaleRep x) := by
  unfold displayedLabelLists
  refine germNhdsList_append ?_ ?_
  swap
  · exact displayedGeneratedLabelDomains_nhds C γ scaleCoeff scaleRep x
  refine germNhdsList_append (germNhdsList_append (baseLabel_nhds C x) ?_) ?_
  · exact germNhdsList_flatMap _ _
      (fun w _ => displayedFactorUseDomains_nhds C γ scaleCoeff scaleRep w)
  · exact germNhdsList_singleton (displayedUseBall_nhds C γ scaleCoeff scaleRep (displayedLabelUse C x))

open Hilbert16.CleanRoom.Series in
private theorem generatedBackgroundDomains_nhds {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (γ : Space m) (t : TransitionRequest m) :
    GermNhdsList b (displayedNativeTransitionBackgroundDomains C γ t) := by
  have known (s : TransitionRequest m) : GermNhdsList b (backgroundChildDomains C s) := by
    intro U domain
    exact backgroundDomain_nhds (exists_of_mem_backgroundChildDomains (K := C) domain)
  exact germNhdsList_append (germNhdsList_append (known t) (known (displayedDeepened C γ t)))
    (germNhdsList_flatMap _ _ (fun s _ => known s))

private theorem displayedTransitionLists_nhds {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (t : TransitionRequest m) :
    GermNhdsList b (displayedTransitionLists F C γ scaleCoeff scaleRep t) := by
  unfold displayedTransitionLists
  refine germNhdsList_append ?_ (displayedLabelLists_nhds C γ scaleCoeff scaleRep _)
  refine germNhdsList_append ?_ ?_
  · refine germNhdsList_append (germNhdsList_append (baseTransition_nhds C t)
      (baseTransition_nhds C (displayedDeepened C γ t))) ?_
    exact germNhdsList_flatMap _ _
      (fun v _ => displayedMainUseDomains_nhds C γ scaleCoeff scaleRep v)
  · refine germNhdsList_append ?_ (generatedBackgroundDomains_nhds C γ t)
    refine germNhdsList_append ?_ (germNhdsList_flatMap _ _ (fun u _ => baseTransition_nhds C u))
    unfold displayedDeepBackgroundTerminalDomains
    apply germNhdsList_flatMap
    intro u _
    split_ifs
    · exact germNhdsList_singleton (ordinaryCoefficient_domain_nhds _)
    · exact germNhdsList_nil

private theorem displayedUseLists_nhds {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (u : PacketDomainUse m) :
    GermNhdsList b (displayedUseLists F C γ scaleCoeff scaleRep u) := by
  exact displayedMainUseDomains_nhds C γ scaleCoeff scaleRep u

/- Proof sketch. Unfold `displayedTransitionLists`, `displayedLabelLists`, `displayedUseLists`,
`displayedMainUseDomains`, `displayedFactorUseDomains` and use `List.mem_append`, `List.mem_flatMap`,
`List.mem_cons`. Every listed set is either a base domain of the base core with the empty extra lists
(`ItemDomainLists.baseTransition`, `baseLabel`, `baseUse`, Blueprint/FlagCalculus/DemandItemFits.lean:56–72:
`PacketRequest.transitionWindowDomains C y` and `PacketRequest.labelTerminalDomains C x` are coefficient domains of
`C`, open and containing the germ (`OrdinaryCoefficient.domain_open`, `contains_germ`); the base core's own lists are
neighbourhoods by `C.transitionDomains_nhds`, `C.labelDomains_nhds`, `C.useDomains_nhds`; `ItemDomainLists.empty`
lists nothing), as in `ItemDomainLists.base_nhds` (IndependentDerivatives/Pending/BaseItemNhds.lean), or a ball
`displayedUseBall F C γ scaleCoeff scaleRep u` of radius `canonicalRadius b (displayedTerminalUseDomain …) / 4 > 0`
(`canonicalRadius_pos` with `displayedTerminalUseDomain_open`, `contains_germ_displayedTerminalUseDomain`), a
neighbourhood by `Metric.ball_mem_nhds`.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77. -/
/-- Every set that the displayed core lists for a transition, a label pair or a domain use is a
neighbourhood of the germ point.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77. -/
theorem displayedItemLists_nhds {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m) (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) :
    (∀ (t : TransitionRequest m) (U : Set (ComplexSpace n)),
      U ∈ displayedTransitionLists F C γ scaleCoeff scaleRep t → U ∈ 𝓝 (fun j => (b j : ℂ))) ∧
    (∀ (x : Bool × PacketLabel m) (U : Set (ComplexSpace n)),
      U ∈ displayedLabelLists F C γ scaleCoeff scaleRep x → U ∈ 𝓝 (fun j => (b j : ℂ))) ∧
    (∀ (u : PacketDomainUse m) (U : Set (ComplexSpace n)),
      U ∈ displayedUseLists F C γ scaleCoeff scaleRep u → U ∈ 𝓝 (fun j => (b j : ℂ))) := by
  exact ⟨fun t U hU => displayedTransitionLists_nhds C γ scaleCoeff scaleRep t U hU,
    fun x U hU => displayedLabelLists_nhds C γ scaleCoeff scaleRep x U hU,
    fun u U hU => displayedUseLists_nhds C γ scaleCoeff scaleRep u U hU⟩

#print axioms displayedGeneratedLabelDomains_nhds

end Hilbert16.ExponentialMonomial
