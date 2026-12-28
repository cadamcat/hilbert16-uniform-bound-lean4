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
import Hilbert16.IndependentDerivatives.Pending.BaseItemBudget
import Hilbert16.IndependentDerivatives.Pending.BaseItemNhds
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanItems
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanTwoCallUses
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanUseCases
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/- A source truncation keeps each retained child when the cutoff grows with the budget. -/
private theorem sourcePrefixTerms_budgetMono {T : PacketTree m n b} {sign : Bool} {j : Fin m}
    {α : Space j.val} {M M' : ℝ} (h : M ≤ M') {a : ℝ}
    (ha : a ∈ (sourcePrefixTruncation T sign j α M).terms) :
    a ∈ (sourcePrefixTruncation T sign j α M').terms := by
  have hc : (sourcePrefixTruncation T sign j α M).cutoff ≤
      (sourcePrefixTruncation T sign j α M').cutoff := by
    show max 0 M + 1 ≤ max 0 M' + 1
    have hmax := max_le_max (le_refl (0 : ℝ)) h
    linarith
  obtain ⟨hchild, hlt⟩ := ((sourcePrefixTruncation T sign j α M).exact_terms a).mp ha
  exact ((sourcePrefixTruncation T sign j α M').exact_terms a).mpr ⟨hchild, lt_of_lt_of_le hlt hc⟩

/- The parent use and the child uses of a transition stay listed at every larger budget. -/
private theorem sourceMainUses_budgetMono (C : PacketCore Tag F n b) (t : TransitionRequest m)
    {B : ℝ} (hB : t.budget ≤ B) {u : PacketDomainUse m} (hu : u ∈ sourceMainUses C t) :
    u ∈ sourceMainUses C { t with budget := B } := by
  unfold sourceMainUses at hu ⊢
  rcases List.mem_cons.mp hu with rfl | hu
  · exact List.mem_cons.mpr (Or.inl rfl)
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨a, Finset.mem_toList.mpr
      (sourcePrefixTerms_budgetMono hB (Finset.mem_toList.mp ha)), rfl⟩))

/- The background child uses of a transition stay listed at every larger budget. -/
private theorem sourceBackgroundUses_budgetMono (C : PacketCore Tag F n b)
    (t : TransitionRequest m) {B : ℝ} (hB : t.budget ≤ B) {u : PacketDomainUse m}
    (hu : u ∈ sourceBackgroundUses C t) :
    u ∈ sourceBackgroundUses C { t with budget := B } := by
  unfold sourceBackgroundUses at hu ⊢
  obtain ⟨l, hl, hu⟩ := List.mem_flatMap.mp hu
  obtain ⟨sign, hsign, hu⟩ := List.mem_flatMap.mp hu
  obtain ⟨j, hj, hu⟩ := List.mem_flatMap.mp hu
  by_cases matched : t.Matches sign j 0
  · have raised : ({ t with budget := B } : TransitionRequest m).Matches sign j 0 := matched
    simp only [sourceMatchingBackgroundUsesAt, if_pos matched] at hu
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    refine List.mem_flatMap.mpr ⟨l, hl, List.mem_flatMap.mpr ⟨sign, hsign,
      List.mem_flatMap.mpr ⟨j, hj, ?_⟩⟩⟩
    simp only [sourceMatchingBackgroundUsesAt, if_pos raised]
    exact List.mem_map.mpr ⟨a, Finset.mem_toList.mpr
      (sourcePrefixTerms_budgetMono hB (Finset.mem_toList.mp ha)), rfl⟩
  · simp [sourceMatchingBackgroundUsesAt, matched] at hu

/- Main and background uses of a transition stay listed together at every larger budget. -/
private theorem sourceTransitionUses_budgetMono (C : PacketCore Tag F n b)
    (t : TransitionRequest m) {B : ℝ} (hB : t.budget ≤ B) {u : PacketDomainUse m}
    (hu : u ∈ sourceMainUses C t ++ sourceBackgroundUses C t) :
    u ∈ sourceMainUses C { t with budget := B } ++
      sourceBackgroundUses C { t with budget := B } := by
  rcases List.mem_append.mp hu with hu | hu
  · exact List.mem_append_left _ (sourceMainUses_budgetMono C t hB hu)
  · exact List.mem_append_right _ (sourceBackgroundUses_budgetMono C t hB hu)

/- Base payload domains read off generated uses are open. -/
private theorem sourceGeneratedPayload_open (C : PacketCore Tag F n b)
    (Y : ItemDomainLists m n b) {ys : List (PacketDomainUse m)} {U : Set (ComplexSpace n)}
    (hU : U ∈ ys.flatMap fun y => Y.baseLabel C (y.sign, y.label) ++ Y.baseUse C y) :
    IsOpen U := by
  obtain ⟨y, _, hUy⟩ := List.mem_flatMap.mp hU
  rcases List.mem_append.mp hUy with hUy | hUy
  · exact Y.baseLabel_open C (y.sign, y.label) U hUy
  · exact Y.baseUse_open C y U hUy

/- Base payload domains read off generated uses are neighbourhoods of the germ. -/
private theorem sourceGeneratedPayload_nhds (C : PacketCore Tag F n b)
    (Y : ItemDomainLists m n b) {ys : List (PacketDomainUse m)} {U : Set (ComplexSpace n)}
    (hU : U ∈ ys.flatMap fun y => Y.baseLabel C (y.sign, y.label) ++ Y.baseUse C y) :
    U ∈ nhds (fun j => (b j : ℂ)) := by
  obtain ⟨y, _, hUy⟩ := List.mem_flatMap.mp hU
  rcases List.mem_append.mp hUy with hUy | hUy
  · exact (Y.base_nhds C).2.1 (y.sign, y.label) U hUy
  · exact (Y.base_nhds C).2.2 y U hUy

/- Raising a transition budget keeps all base transition domains and all generated payload domains. -/
private theorem sourceTransitionPayload_budget (C : PacketCore Tag F n b)
    (Y : ItemDomainLists m n b) (t : TransitionRequest m) {B : ℝ} (hB : t.budget ≤ B)
    {U : Set (ComplexSpace n)}
    (hU : U ∈ Y.baseTransition C t ++
      (sourceMainUses C t ++ sourceBackgroundUses C t).flatMap
        fun y => Y.baseLabel C (y.sign, y.label) ++ Y.baseUse C y) :
    U ∈ Y.baseTransition C { t with budget := B } ++
      (sourceMainUses C { t with budget := B } ++
        sourceBackgroundUses C { t with budget := B }).flatMap
        fun y => Y.baseLabel C (y.sign, y.label) ++ Y.baseUse C y := by
  rcases List.mem_append.mp hU with hU | hU
  · exact List.mem_append_left _ (Y.baseTransition_budget C t B U hB hU)
  · obtain ⟨y, hy, hUy⟩ := List.mem_flatMap.mp hU
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨y, sourceTransitionUses_budgetMono C t hB hy, hUy⟩)

/- A new generated use charges its base label and base use payloads to a new original use or
a new original transition. -/
private theorem newUse_charges_basePayload (C : PacketCore Tag F n b)
    (Y X : ItemDomainLists m n b)
    (huse : ∀ u : PacketDomainUse m, X.use u =
      [u].flatMap fun y =>
        Y.baseLabel C (y.sign, y.label) ++ Y.baseUse C y)
    (hlabel : ∀ x : Bool × PacketLabel m, X.label x =
      Y.baseLabel C x ++
      (sourceLabelBandUses x).flatMap fun y =>
        Y.baseLabel C (y.sign, y.label) ++ Y.baseUse C y)
    (htrans : ∀ t : TransitionRequest m, X.transition t =
      Y.baseTransition C t ++
        (sourceMainUses C t ++ sourceBackgroundUses C t).flatMap fun y =>
          Y.baseLabel C (y.sign, y.label) ++ Y.baseUse C y)
    {K L : PacketRequest m n k b} {y : PacketDomainUse m}
    (hy : y ∈ (buildInitialSourcePlan C L).working.domainUses)
    (hnew : y ∉ (buildInitialSourcePlan C K).working.domainUses)
    {U : Set (ComplexSpace n)}
    (hU : U ∈ Y.baseLabel C (y.sign, y.label) ++ Y.baseUse C y) :
    PacketRequest.NewBaseItemDomain C X K L U := by
  rcases initialSourcePlan_newUse_from_new_item C K L y hy hnew with ⟨hvL, hvK⟩ | ⟨x, hxL, hxK, hvx⟩ | ⟨t, htL, htK, hvt⟩
  · refine Or.inr (Or.inr ⟨y, hvL, hvK, ?_⟩)
    rw [ItemDomainLists.baseUse, huse]
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨y, List.mem_singleton_self _, hU⟩)
  · refine Or.inr (Or.inl ⟨x, hxL, hxK, ?_⟩)
    rw [ItemDomainLists.baseLabel, hlabel]
    exact List.mem_append_right _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨y, hvx, hU⟩))
  · refine Or.inl ⟨t, htL, htK, ?_⟩
    rw [ItemDomainLists.baseTransition, htrans]
    have hvmem : y ∈ sourceMainUses C t ++ sourceBackgroundUses C t := by
      rcases hvt with hvt | hvt
      · exact List.mem_append_left _ hvt
      · exact List.mem_append_right _ hvt
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨y, hvmem, hU⟩))

/- Pull arbitrary fixed payload lists through the actual initial source plan.
New generated uses keep their SAME original use/transition; common zeros cancel.
New labels charge to their announcement or the transition whose parent they name.
Use base nhds/open/budget fields and finite flatMap membership.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127. -/
/-- Fixed arbitrary payload lists of two initial source plans pull back to finite
lists of the original items, chosen before either request.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127,245–313. -/
theorem initialSourcePlan_pullbackBaseDomains_exists
    (C : PacketCore Tag F n b) (Y : ItemDomainLists m n b) :
    let payload := fun y : PacketDomainUse m =>
      Y.baseLabel C (y.sign, y.label) ++ Y.baseUse C y
    let labelList := fun x : Bool × PacketLabel m =>
      Y.baseLabel C x ++
      (sourceLabelBandUses x).flatMap payload
    let useList := fun u : PacketDomainUse m =>
      [u].flatMap payload
    let transitionList := fun t : TransitionRequest m =>
      Y.baseTransition C t ++
        (sourceMainUses C t ++ sourceBackgroundUses C t).flatMap payload
    ∃ X : ItemDomainLists m n b,
      X.label = labelList ∧
      X.use = useList ∧
      X.transition = transitionList ∧
      ∀ (K L : PacketRequest m n k b) (U : Set (ComplexSpace n)),
        PacketRequest.NewBaseItemDomain C Y
          (buildInitialSourcePlan C K).working
          (buildInitialSourcePlan C L).working U →
        PacketRequest.NewBaseItemDomain C X K L U := by
  intro payload labelList useList transitionList
  let X : ItemDomainLists m n b := {
    transition := transitionList
    label := labelList
    use := useList
    transition_nhds := fun t U hU => by
      rcases List.mem_append.mp hU with hU | hU
      · exact (Y.base_nhds C).1 t U hU
      · exact sourceGeneratedPayload_nhds C Y hU
    label_nhds := fun x U hU => (List.mem_append.mp hU).elim
      ((Y.base_nhds C).2.1 x U) (sourceGeneratedPayload_nhds C Y)
    use_nhds := fun _ _ hU => sourceGeneratedPayload_nhds C Y hU
    transition_budget := fun t _ _ hB hU => sourceTransitionPayload_budget C Y t hB hU
    transition_open := fun t U hU => by
      rcases List.mem_append.mp hU with hU | hU
      · exact Y.baseTransition_open C t U hU
      · exact sourceGeneratedPayload_open C Y hU
    label_open := fun x U hU => (List.mem_append.mp hU).elim
      (Y.baseLabel_open C x U) (sourceGeneratedPayload_open C Y)
    use_open := fun _ _ hU => sourceGeneratedPayload_open C Y hU }
  have huse : ∀ u : PacketDomainUse m, X.use u =
      [u].flatMap fun y =>
        Y.baseLabel C (y.sign, y.label) ++ Y.baseUse C y := fun _ => rfl
  have hlabel : ∀ x : Bool × PacketLabel m, X.label x =
      Y.baseLabel C x ++
      (sourceLabelBandUses x).flatMap fun y =>
        Y.baseLabel C (y.sign, y.label) ++ Y.baseUse C y := fun _ => rfl
  have htrans : ∀ t : TransitionRequest m, X.transition t =
      Y.baseTransition C t ++
        (sourceMainUses C t ++ sourceBackgroundUses C t).flatMap fun y =>
          Y.baseLabel C (y.sign, y.label) ++ Y.baseUse C y := fun _ => rfl
  refine ⟨X, rfl, rfl, rfl, ?_⟩
  intro K L U hU
  rcases hU with ⟨t, htL, htK, hUt⟩ | ⟨x, hxL, hxK, hUx⟩ | ⟨y, hyL, hyK, hUy⟩
  · rw [buildInitialSourcePlan_transitions C L] at htL
    rw [buildInitialSourcePlan_transitions C K] at htK
    refine Or.inl ⟨t, htL, htK, ?_⟩
    rw [ItemDomainLists.baseTransition]
    exact List.mem_append_right _ (List.mem_append_left _ hUt)
  · rcases (mem_buildInitialSourcePlan_labels C L x).mp hxL with
        (listed | zero) | ⟨t, htL, parent⟩
    · refine Or.inr (Or.inl ⟨x, listed, ?_, ?_⟩)
      · intro old
        exact hxK ((mem_buildInitialSourcePlan_labels C K x).mpr (Or.inl (Or.inl old)))
      · rw [ItemDomainLists.baseLabel]
        exact List.mem_append_right _ (List.mem_append_left _ hUx)
    · exact (hxK ((mem_buildInitialSourcePlan_labels C K x).mpr (Or.inl (Or.inr zero)))).elim
    · have htK : t ∉ K.transitions := fun old =>
        hxK ((mem_buildInitialSourcePlan_labels C K x).mpr (Or.inr ⟨t, old, parent⟩))
      refine Or.inl ⟨t, htL, htK, ?_⟩
      rw [ItemDomainLists.baseTransition, htrans]
      let y := sourceParentUse t
      have hy : y ∈ sourceMainUses C t ++ sourceBackgroundUses C t :=
        List.mem_append_left _ (List.mem_cons_self ..)
      have key : (y.sign, y.label) = x := parent
      have hU : U ∈ Y.baseLabel C (y.sign, y.label) ++ Y.baseUse C y := by
        exact List.mem_append_left _ (key.symm ▸ hUx)
      exact List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨y, hy, hU⟩))
  · exact newUse_charges_basePayload C Y X huse hlabel htrans hyL hyK (List.mem_append_right _ hUy)

#print axioms initialSourcePlan_pullbackBaseDomains_exists

end Hilbert16.OrdinaryPacketPackages
