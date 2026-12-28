import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.DerivHistories
import Hilbert16.IndependentDerivatives.DerivItemLists
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanItems
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanTwoCallUses
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanUseCases
import Hilbert16.Retest.FormalArray
/-!
# The room fit of a derivative output request

A derivative state request has the labels and uses of the source plan of its derivative request
(`derivSrc`), so an output request of a derivative transport adds, besides the items of the later
request, the uses that the source plan generates from them. Its room fit follows from the given
fit when the core lists the generated items with the generating ones (`derivTransitionLists`,
`derivLabelLists`, `derivUseLists`) and the earlier request is closed under the source plan.
Source: 03-separation.tex:91–112,1108–1116,1146–1162; 04-calculus.tex:46–77,95–127,245–313.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Set Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus
open Hilbert16.OrdinaryPacketPackages (sourceMainUses sourceBackgroundUses sourceLabelBandUses
  buildInitialSourcePlan_domainUses mem_buildInitialSourcePlan_labels
  initialSourcePlan_newUse_from_new_item initialSourcePlan_newLabel_from_new_item
  newTerminalLabel_of_sourcePlan)

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The uses which the source plan of a core generates from one transition are among those of the
derivative lists: the plan reads background children at the prefix which matches the transition.
Source: 03-separation.tex:91–98; 04-calculus.tex:101–127,141–158. -/
private theorem generatedUse_mem_derivSourceUses {C core : PacketCore Tag F n b}
    (hbatlas : core.backgroundAtlas = C.backgroundAtlas) {t : TransitionRequest m} {u : PacketDomainUse m}
    (used : u ∈ sourceMainUses core t ∨ u ∈ sourceBackgroundUses core t) :
    u ∈ derivSourceUses C core.tree t := by
  classical
  unfold derivSourceUses
  rcases used with main | background
  · exact List.mem_append_left _ main
  · apply List.mem_append_right
    simp only [sourceBackgroundUses, List.mem_flatMap] at background
    obtain ⟨l, hl, sign, hsign, j, hj, cut⟩ := background
    unfold sourceMatchingBackgroundUsesAt at cut
    split_ifs at cut
    · rw [hbatlas] at cut
      exact List.mem_flatMap.mpr ⟨l, hl, List.mem_flatMap.mpr ⟨sign, hsign, List.mem_flatMap.mpr ⟨j, hj, cut⟩⟩⟩
    · exact (List.not_mem_nil cut).elim

/-- The lists of a label's own band use are lists of the label.
Source: 03-separation.tex:91–98,132–147; 04-calculus.tex:95–109. -/
private theorem bandUseLists_subset {C : PacketCore Tag F n b} (X : ItemDomainLists m n b)
    {x : Bool × PacketLabel m} {u : PacketDomainUse m} (band : u ∈ sourceLabelBandUses x)
    {U : Set (ComplexSpace n)} (hU : U ∈ derivUseLists C X u) : U ∈ derivLabelLists C X x := by
  unfold sourceLabelBandUses at band
  split_ifs at band with below
  · obtain rfl := List.mem_singleton.mp band
    unfold derivLabelLists
    unfold derivUseLists at hU
    rcases List.mem_append.mp hU with first | own
    · rcases List.mem_append.mp first with use | label
      · exact List.mem_append_right _ (by rw [dite_eq_left below]; exact use)
      · exact List.mem_append_left _ label
    · exact List.mem_append_right _ own
  · exact (List.not_mem_nil band).elim

/-- The lists of the parent label of a transition are lists of the transition.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:101–127. -/
private theorem parentLabelLists_subset {C : PacketCore Tag F n b} (X : ItemDomainLists m n b)
    {tree : PacketTree m n b} {t : TransitionRequest m} {U : Set (ComplexSpace n)}
    (hU : U ∈ derivLabelLists C X (t.sign, ⟨t.band.castSucc, t.prefixValues⟩)) :
    U ∈ derivTransitionLists C X tree t := by
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨sourceParentUse t, List.mem_append_left _ List.mem_cons_self, ?_⟩
  unfold derivUseLists
  rcases List.mem_append.mp hU with label | band
  · exact List.mem_append_left _ (List.mem_append_right _ label)
  · split_ifs at band
    · exact List.mem_append_left _ (List.mem_append_left _ band)
    · exact (List.not_mem_nil band).elim

/-- The room fit of a source-plan output request: the later request's fit gives the fit of a request with the
labels and uses of its source plan and its transitions, whose new requirements contain the earlier room,
when the core's lists are source-closed and the earlier request is closed under the source plan.
Source: 03-separation.tex:91–112,1108–1116,1146–1162; 04-calculus.tex:46–77,95–127. -/
theorem sourcePlan_outputRoomFits (C core : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    (hbatlas : core.backgroundAtlas = C.backgroundAtlas)
    (ht : ∀ t, core.transitionDomains t = derivTransitionLists C X core.tree t)
    (hl : ∀ x, core.labelDomains x = derivLabelLists C X x)
    (hu : ∀ u, core.useDomains u = derivUseLists C X u)
    (L R' P : PacketRequest m n k b)
    (hclosedLabels : (buildInitialSourcePlan core L).working.labels ⊆ L.labels)
    (hclosedUses : ∀ u ∈ (buildInitialSourcePlan core L).working.domainUses, u ∈ L.domainUses)
    (hfit : OrdinaryRoomFits core L R')
    (hlabels : P.labels = (buildInitialSourcePlan core R').working.labels)
    (huses : P.domainUses = (buildInitialSourcePlan core R').working.domainUses)
    (htrans : P.transitions = R'.transitions)
    (hreq : ∀ U ∈ P.ordinaryDomainRequirements, U ∉ L.ordinaryDomainRequirements →
      closure L.ordinary.larger ⊆ U) :
    OrdinaryRoomFits core L P := by
  classical
  obtain ⟨fitLabel, _, fitItem⟩ := hfit
  have plannedLabel {x : Bool × PacketLabel m} (h : x ∈ P.labels) :
      x ∈ (buildInitialSourcePlan core R').working.labels := by rwa [hlabels] at h
  have plannedUse {u : PacketDomainUse m} (h : u ∈ P.domainUses) :
      u ∈ (buildInitialSourcePlan core R').working.domainUses := by rwa [huses] at h
  have asked {t : TransitionRequest m} (h : t ∈ P.transitions) : t ∈ R'.transitions := by rwa [htrans] at h
  have kept := (buildInitialSourcePlan core L).refines
  refine ⟨?_, hreq, ?_⟩
  · intro sign α terminal new
    have planned : PacketRequest.NewLabel core (buildInitialSourcePlan core L).working
        (buildInitialSourcePlan core R').working sign α := by
      rcases new with ⟨h, fresh⟩ | ⟨u, h, fresh, rest⟩ | ⟨t, h, fresh, rest⟩
      · exact Or.inl ⟨plannedLabel h, fun old => fresh (hclosedLabels old)⟩
      · exact Or.inr (Or.inl ⟨u, plannedUse h, fun old => fresh (hclosedUses u old), rest⟩)
      · exact Or.inr (Or.inr ⟨t, asked h, fresh, rest⟩)
    apply fitLabel sign α terminal
    rcases newTerminalLabel_of_sourcePlan core L R' sign α terminal planned with
      ⟨h, fresh⟩ | ⟨u, h, fresh, rest⟩ | ⟨t, h, fresh, rest⟩
    · exact Or.inl ⟨h, fun old => fresh (kept.1 old)⟩
    · exact Or.inr (Or.inl ⟨u, h, fun old => fresh (kept.2.2.2.1 u old), rest⟩)
    · exact Or.inr (Or.inr ⟨t, h, fresh, rest⟩)
  · intro U new
    rcases new with ⟨t, h, fresh, hU⟩ | ⟨x, h, fresh, hU⟩ | ⟨u, h, fresh, hU⟩
    · exact fitItem U (Or.inl ⟨t, asked h, fresh, hU⟩)
    · rcases initialSourcePlan_newLabel_from_new_item core L R' x (plannedLabel h)
          (fun old => fresh (hclosedLabels old)) with ⟨listed, absent⟩ | ⟨t, listed, absent, rfl⟩
      · exact fitItem U (Or.inr (Or.inl ⟨x, listed, absent, hU⟩))
      · rw [hl] at hU
        refine fitItem U (Or.inl ⟨t, listed, absent, ?_⟩)
        rw [ht t]
        exact parentLabelLists_subset X hU
    · rcases initialSourcePlan_newUse_from_new_item core L R' u (plannedUse h)
          (fun old => fresh (hclosedUses u old)) with
        ⟨listed, absent⟩ | ⟨x, listed, absent, band⟩ | ⟨t, listed, absent, used⟩
      · exact fitItem U (Or.inr (Or.inr ⟨u, listed, absent, hU⟩))
      · refine fitItem U (Or.inr (Or.inl ⟨x, listed, absent, ?_⟩))
        rw [hu u] at hU
        rw [hl x]
        exact bandUseLists_subset X band hU
      · refine fitItem U (Or.inl ⟨t, listed, absent, ?_⟩)
        rw [hu u] at hU
        rw [ht t]
        apply List.mem_append_right
        exact List.mem_flatMap.mpr ⟨u, generatedUse_mem_derivSourceUses hbatlas used, hU⟩

/-- A request with the labels, uses and transitions of a source plan is closed under the source
plan. Source: 03-separation.tex:91–98,1108–1116; 04-calculus.tex:34–42,101–127. -/
theorem sourcePlan_closed (C : PacketCore Tag F n b) (r L : PacketRequest m n k b)
    (hLlabels : L.labels = (buildInitialSourcePlan C r).working.labels)
    (hLuses : L.domainUses = (buildInitialSourcePlan C r).working.domainUses)
    (hLtrans : L.transitions = r.transitions) :
    (buildInitialSourcePlan C L).working.labels ⊆ L.labels ∧
      ∀ u ∈ (buildInitialSourcePlan C L).working.domainUses, u ∈ L.domainUses := by
  classical
  have trans : L.transitions = (buildInitialSourcePlan C r).working.transitions := hLtrans
  constructor
  · intro x hx
    rcases (mem_buildInitialSourcePlan_labels C L x).mp hx with (listed | zero) | ⟨t, listed, parent⟩
    · exact listed
    · rw [hLlabels]
      exact (mem_buildInitialSourcePlan_labels C r x).mpr (Or.inl (Or.inr zero))
    · rw [hLlabels]
      exact (mem_buildInitialSourcePlan_labels C r x).mpr (Or.inr ⟨t, hLtrans ▸ listed, parent⟩)
  · intro u hu
    have bands : L.mainBandUses = (buildInitialSourcePlan C r).working.mainBandUses := by
      unfold PacketRequest.mainBandUses
      rw [hLlabels]
    have same : (buildInitialSourcePlan C L).working.domainUses =
        (buildInitialSourcePlan C (buildInitialSourcePlan C r).working).working.domainUses := by
      rw [buildInitialSourcePlan_domainUses C L,
        buildInitialSourcePlan_domainUses C (buildInitialSourcePlan C r).working, bands, hLuses, trans]
    have again : (buildInitialSourcePlan C (buildInitialSourcePlan C r).working).working.domainUses =
        (buildInitialSourcePlan C r).working.domainUses := (buildInitialSourcePlan_items_idempotent C r).2
    rw [same, again] at hu
    rwa [hLuses]

/-- A request with the labels and uses of the source plan of a derivative request `r`, and the transitions of `r`, is
closed under the source plan: a derivative state request (`DerivHistory.workingRequest`) and its rooms' variants.
Source: 03-separation.tex:91–98,1108–1116; 04-calculus.tex:34–42,101–127. -/
theorem derivWorking_sourceClosed {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
    {slot : ComplexDerivativeSlot (n + k)} (K : DerivativeConstruction C S slot)
    (r L : PacketRequest m n k b)
    (hLlabels : L.labels = (derivSrc K r).labels)
    (hLuses : L.domainUses = (derivSrc K r).domainUses)
    (hLtrans : L.transitions = r.transitions) :
    (buildInitialSourcePlan K.core L).working.labels ⊆ L.labels ∧
      ∀ u ∈ (buildInitialSourcePlan K.core L).working.domainUses, u ∈ L.domainUses :=
  sourcePlan_closed K.core r L hLlabels hLuses hLtrans

#print axioms sourcePlan_outputRoomFits
#print axioms derivWorking_sourceClosed

end Hilbert16.IndependentDerivatives
