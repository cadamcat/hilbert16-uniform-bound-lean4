import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.SolvedBackgroundDomains
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.Retest.FormalArray
noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open scoped Topology

variable {m n k : ℕ} {b : Space n}

/-- A list of ordinary domains all of whose sets are open. -/
private abbrev OpenList (_b : Space n) (L : List (Set (ComplexSpace n))) : Prop :=
  ∀ U ∈ L, IsOpen U

private theorem openList_nil : OpenList b [] := by
  intro U hU
  cases hU

private theorem openList_append {L L' : List (Set (ComplexSpace n))}
    (h : OpenList b L) (h' : OpenList b L') : OpenList b (L ++ L') := by
  intro U hU
  rcases List.mem_append.mp hU with hU | hU
  · exact h U hU
  · exact h' U hU

private theorem openList_flatMap {α : Type} (l : List α)
    (f : α → List (Set (ComplexSpace n))) (h : ∀ a ∈ l, OpenList b (f a)) :
    OpenList b (l.flatMap f) := by
  intro U hU
  obtain ⟨a, ha, hU⟩ := List.mem_flatMap.mp hU
  exact h a ha U hU

private theorem openList_singleton {U : Set (ComplexSpace n)}
    (hU : IsOpen U) : OpenList b [U] := by
  intro V hV
  rw [List.mem_singleton.mp hV]
  exact hU

/-- The domain of an ordinary coefficient is open. -/
private theorem ordinaryCoefficient_domain_open {c : ComplexOrdinaryGerm b}
    (K : OrdinaryCoefficient n b c) : IsOpen K.domain :=
  K.domain_open

private theorem baseTransition_open {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (t : TransitionRequest m) :
    OpenList b (ItemDomainLists.baseTransition C ItemDomainLists.empty t) := by
  intro U hU
  exact ItemDomainLists.baseTransition_open C ItemDomainLists.empty t U hU

private theorem baseLabel_open {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (x : Bool × PacketLabel m) :
    OpenList b (ItemDomainLists.baseLabel C ItemDomainLists.empty x) := by
  intro U hU
  exact ItemDomainLists.baseLabel_open C ItemDomainLists.empty x U hU

private theorem baseUse_open {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (u : PacketDomainUse m) :
    OpenList b (ItemDomainLists.baseUse C ItemDomainLists.empty u) := by
  intro U hU
  exact ItemDomainLists.baseUse_open C ItemDomainLists.empty u U hU

private theorem displayedUseBall_open {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (u : PacketDomainUse m) :
    IsOpen (displayedUseBall F C γ scaleCoeff scaleRep u) := by
  unfold displayedUseBall
  exact Metric.isOpen_ball

private theorem displayedFactorUseDomains_open {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (w : PacketDomainUse m) :
    OpenList b (displayedFactorUseDomains F C γ scaleCoeff scaleRep w) := by
  unfold displayedFactorUseDomains
  exact openList_append (baseUse_open C w)
    (openList_singleton (displayedUseBall_open C γ scaleCoeff scaleRep w))

private theorem displayedMainUseDomains_open {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (v : PacketDomainUse m) :
    OpenList b (displayedMainUseDomains F C γ scaleCoeff scaleRep v) := by
  unfold displayedMainUseDomains
  refine openList_append (displayedFactorUseDomains_open C γ scaleCoeff scaleRep v) ?_
  refine openList_append (openList_flatMap _ _
    (fun w _ => displayedFactorUseDomains_open C γ scaleCoeff scaleRep w)) ?_
  split_ifs
  · exact baseLabel_open C (v.sign, v.label)
  · exact openList_nil

/-- The domains of the fixed native factors and main band use are open. -/
theorem displayedGeneratedLabelDomains_open {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (x : Bool × PacketLabel m) (U : Set (ComplexSpace n))
    (listed : U ∈ displayedGeneratedLabelDomains C γ scaleCoeff scaleRep x) : IsOpen U := by
  rcases List.mem_append.mp listed with factor | occurrence
  · obtain ⟨y, _, domain⟩ := List.mem_flatMap.mp factor
    exact C.labelDomains_open y U domain
  · obtain ⟨u, _, domain⟩ := List.mem_flatMap.mp occurrence
    exact displayedMainUseDomains_open C γ scaleCoeff scaleRep u U domain

private theorem displayedLabelLists_open {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (x : Bool × PacketLabel m) :
    OpenList b (displayedLabelLists F C γ scaleCoeff scaleRep x) := by
  unfold displayedLabelLists
  refine openList_append ?_ ?_
  swap
  · exact displayedGeneratedLabelDomains_open C γ scaleCoeff scaleRep x
  refine openList_append (openList_append (baseLabel_open C x) ?_) ?_
  · exact openList_flatMap _ _
      (fun w _ => displayedFactorUseDomains_open C γ scaleCoeff scaleRep w)
  · exact openList_singleton (displayedUseBall_open C γ scaleCoeff scaleRep (displayedLabelUse C x))

open Hilbert16.CleanRoom.Series in
private theorem generatedBackgroundDomains_open {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (γ : Space m) (t : TransitionRequest m) :
    OpenList b (displayedNativeTransitionBackgroundDomains C γ t) := by
  have known (s : TransitionRequest m) : OpenList b (backgroundChildDomains C s) := by
    intro U domain
    exact backgroundDomain_open (exists_of_mem_backgroundChildDomains (K := C) domain)
  exact openList_append (openList_append (known t) (known (displayedDeepened C γ t)))
    (openList_flatMap _ _ (fun s _ => known s))

private theorem displayedTransitionLists_open {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (t : TransitionRequest m) :
    OpenList b (displayedTransitionLists F C γ scaleCoeff scaleRep t) := by
  unfold displayedTransitionLists
  refine openList_append ?_ (displayedLabelLists_open C γ scaleCoeff scaleRep _)
  refine openList_append ?_ ?_
  · refine openList_append (openList_append (baseTransition_open C t)
      (baseTransition_open C (displayedDeepened C γ t))) ?_
    exact openList_flatMap _ _
      (fun v _ => displayedMainUseDomains_open C γ scaleCoeff scaleRep v)
  · refine openList_append ?_ (generatedBackgroundDomains_open C γ t)
    refine openList_append ?_ (openList_flatMap _ _ (fun u _ => baseTransition_open C u))
    unfold displayedDeepBackgroundTerminalDomains
    apply openList_flatMap
    intro u _
    split_ifs
    · exact openList_singleton (ordinaryCoefficient_domain_open _)
    · exact openList_nil

private theorem displayedUseLists_open {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (u : PacketDomainUse m) :
    OpenList b (displayedUseLists F C γ scaleCoeff scaleRep u) := by
  exact displayedMainUseDomains_open C γ scaleCoeff scaleRep u

/- Sketch. Mirror `displayedItemLists_nhds` (same directory) with `IsOpen`: coefficient domains by
`OrdinaryCoefficient.domain_open`, balls by `Metric.isOpen_ball`, base lists by the `PacketCore`
openness laws and `ItemDomainLists.base*_open` (Blueprint/FlagCalculus/DemandItemFits.lean).
source: 03-separation.tex:91–112; 04-calculus.tex:46–77.
constants: none. -/
/-- Every listed domain is open.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
theorem displayedItemLists_open {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m) (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) :
    (∀ (t : TransitionRequest m) (U : Set (ComplexSpace n)),
      U ∈ displayedTransitionLists F C γ scaleCoeff scaleRep t → IsOpen U) ∧
    (∀ (x : Bool × PacketLabel m) (U : Set (ComplexSpace n)),
      U ∈ displayedLabelLists F C γ scaleCoeff scaleRep x → IsOpen U) ∧
    (∀ (u : PacketDomainUse m) (U : Set (ComplexSpace n)),
      U ∈ displayedUseLists F C γ scaleCoeff scaleRep u → IsOpen U) := by
  exact ⟨fun t U hU => displayedTransitionLists_open C γ scaleCoeff scaleRep t U hU,
    fun x U hU => displayedLabelLists_open C γ scaleCoeff scaleRep x U hU,
    fun u U hU => displayedUseLists_open C γ scaleCoeff scaleRep u U hU⟩

#print axioms displayedGeneratedLabelDomains_open

end Hilbert16.ExponentialMonomial
