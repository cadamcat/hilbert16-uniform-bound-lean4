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
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanItems
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanTwoCallUses
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanUseCases
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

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

/- Domains read off generated uses are open, because each is a core label domain or a core use
domain. -/
private theorem sourceGeneratedDomains_open (C : PacketCore Tag F n b)
    {ys : List (PacketDomainUse m)} {U : Set (ComplexSpace n)}
    (hU : U ∈ ys.flatMap fun y => C.labelDomains (y.sign, y.label) ++ C.useDomains y) :
    IsOpen U := by
  obtain ⟨y, _, hUy⟩ := List.mem_flatMap.mp hU
  rcases List.mem_append.mp hUy with hUy | hUy
  · exact C.labelDomains_open (y.sign, y.label) U hUy
  · exact C.useDomains_open y U hUy

/- Domains read off generated uses are neighbourhoods of the germ, by the same core fields. -/
private theorem sourceGeneratedDomains_nhds (C : PacketCore Tag F n b)
    {ys : List (PacketDomainUse m)} {U : Set (ComplexSpace n)}
    (hU : U ∈ ys.flatMap fun y => C.labelDomains (y.sign, y.label) ++ C.useDomains y) :
    U ∈ nhds (fun j => (b j : ℂ)) := by
  obtain ⟨y, _, hUy⟩ := List.mem_flatMap.mp hU
  rcases List.mem_append.mp hUy with hUy | hUy
  · exact C.labelDomains_nhds (y.sign, y.label) U hUy
  · exact C.useDomains_nhds y U hUy

/- Raising a transition budget only adds canonical child uses, so every listed domain remains. -/
private theorem sourceTransitionDomains_budget (C : PacketCore Tag F n b)
    (t : TransitionRequest m) {B : ℝ} (hB : t.budget ≤ B) {U : Set (ComplexSpace n)}
    (hU : U ∈ (sourceMainUses C t ++ sourceBackgroundUses C t).flatMap
      fun y => C.labelDomains (y.sign, y.label) ++ C.useDomains y) :
    U ∈ (sourceMainUses C { t with budget := B } ++
      sourceBackgroundUses C { t with budget := B }).flatMap
      fun y => C.labelDomains (y.sign, y.label) ++ C.useDomains y := by
  obtain ⟨y, hy, hUy⟩ := List.mem_flatMap.mp hU
  exact List.mem_flatMap.mpr
    ⟨y, sourceTransitionUses_budgetMono C t hB hy, hUy⟩

/- A new generated use charges its label domains and use domains to a new original use, through
`X.use`, or to a new original transition, through `X.transition`. -/
private theorem newUse_charges_baseItem (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    (huse : ∀ u : PacketDomainUse m, X.use u =
      [u].flatMap fun y =>
        C.labelDomains (y.sign, y.label) ++ C.useDomains y)
    (hlabel : ∀ x : Bool × PacketLabel m, X.label x =
      (sourceLabelBandUses x).flatMap fun y =>
        C.labelDomains (y.sign, y.label) ++ C.useDomains y)
    (htrans : ∀ t : TransitionRequest m, X.transition t =
      (sourceMainUses C t ++ sourceBackgroundUses C t).flatMap fun y =>
        C.labelDomains (y.sign, y.label) ++ C.useDomains y)
    {K L : PacketRequest m n k b} {y : PacketDomainUse m}
    (hy : y ∈ (buildInitialSourcePlan C L).working.domainUses)
    (hnew : y ∉ (buildInitialSourcePlan C K).working.domainUses)
    {U : Set (ComplexSpace n)}
    (hU : U ∈ C.labelDomains (y.sign, y.label) ++ C.useDomains y) :
    PacketRequest.NewBaseItemDomain C X K L U := by
  rcases initialSourcePlan_newUse_from_new_item C K L y hy hnew with ⟨hvL, hvK⟩ | ⟨x, hxL, hxK, hvx⟩ | ⟨t, htL, htK, hvt⟩
  · refine Or.inr (Or.inr ⟨y, hvL, hvK, ?_⟩)
    rw [ItemDomainLists.baseUse, huse]
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨y, List.mem_singleton_self _, hU⟩)
  · refine Or.inr (Or.inl ⟨x, hxL, hxK, ?_⟩)
    rw [ItemDomainLists.baseLabel, hlabel]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨y, hvx, hU⟩)
  · refine Or.inl ⟨t, htL, htK, ?_⟩
    rw [ItemDomainLists.baseTransition, htrans]
    have hvmem : y ∈ sourceMainUses C t ++ sourceBackgroundUses C t := by
      rcases hvt with hvt | hvt
      · exact List.mem_append_left _ hvt
      · exact List.mem_append_right _ hvt
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨y, hvmem, hU⟩)

/- Construct the specified finite metadata before either request. Each
generated use contributes its label domains and use domains. Their openness
and neighbourhood fields come from C. Increasing a transition budget only
adds canonical child uses, so its metadata lists satisfy transition_budget.
For a new item of the later plan, original labels/transitions pay directly.
A generated parent label charges to its new transition. Common zero-prefix
uses and unchanged generators cancel. This supplies no room-cut clause. -/
theorem initialSourcePlan_newItemDomains_exists (C : PacketCore Tag F n b) :
    let domains := fun y : PacketDomainUse m =>
      C.labelDomains (y.sign, y.label) ++ C.useDomains y
    let labelList := fun x : Bool × PacketLabel m =>
      (sourceLabelBandUses x).flatMap domains
    let useList := fun u : PacketDomainUse m =>
      [u].flatMap domains
    let transitionList := fun t : TransitionRequest m =>
      (sourceMainUses C t ++ sourceBackgroundUses C t).flatMap domains
    ∃ X : ItemDomainLists m n b,
      X.label = labelList ∧
      X.use = useList ∧
      X.transition = transitionList ∧
      ∀ (K L : PacketRequest m n k b) (U : Set (ComplexSpace n)),
        PacketRequest.NewItemDomain C
          (buildInitialSourcePlan C K).working
          (buildInitialSourcePlan C L).working U →
        PacketRequest.NewBaseItemDomain C X K L U := by
  intro domains labelList useList transitionList
  let X : ItemDomainLists m n b := {
    transition := transitionList
    label := labelList
    use := useList
    transition_nhds := fun _ _ hU => sourceGeneratedDomains_nhds C hU
    label_nhds := fun _ _ hU => sourceGeneratedDomains_nhds C hU
    use_nhds := fun _ _ hU => sourceGeneratedDomains_nhds C hU
    transition_budget := fun t _ _ hB hU => sourceTransitionDomains_budget C t hB hU
    transition_open := fun _ _ hU => sourceGeneratedDomains_open C hU
    label_open := fun _ _ hU => sourceGeneratedDomains_open C hU
    use_open := fun _ _ hU => sourceGeneratedDomains_open C hU }
  have huse : ∀ u : PacketDomainUse m, X.use u =
      [u].flatMap fun y =>
        C.labelDomains (y.sign, y.label) ++ C.useDomains y := fun _ => rfl
  have hlabel : ∀ x : Bool × PacketLabel m, X.label x =
      (sourceLabelBandUses x).flatMap fun y =>
        C.labelDomains (y.sign, y.label) ++ C.useDomains y := fun _ => rfl
  have htrans : ∀ t : TransitionRequest m, X.transition t =
      (sourceMainUses C t ++ sourceBackgroundUses C t).flatMap fun y =>
        C.labelDomains (y.sign, y.label) ++ C.useDomains y := fun _ => rfl
  refine ⟨X, rfl, rfl, rfl, ?_⟩
  intro K L U hU
  rcases hU with ⟨t, htL, htK, hUt⟩ | ⟨x, hxL, hxK, hUx⟩ | ⟨y, hyL, hyK, hUy⟩
  · rw [buildInitialSourcePlan_transitions C L] at htL
    rw [buildInitialSourcePlan_transitions C K] at htK
    refine Or.inl ⟨t, htL, htK, ?_⟩
    rw [ItemDomainLists.baseTransition]
    exact List.mem_append_left _ (List.mem_append_right _ hUt)
  · rcases (mem_buildInitialSourcePlan_labels C L x).mp hxL with
        (listed | zero) | ⟨t, htL, parent⟩
    · refine Or.inr (Or.inl ⟨x, listed, ?_, ?_⟩)
      · intro old
        exact hxK ((mem_buildInitialSourcePlan_labels C K x).mpr (Or.inl (Or.inl old)))
      · rw [ItemDomainLists.baseLabel]
        exact List.mem_append_left _ (List.mem_append_right _ hUx)
    · exact (hxK ((mem_buildInitialSourcePlan_labels C K x).mpr (Or.inl (Or.inr zero)))).elim
    · have htK : t ∉ K.transitions := fun old =>
        hxK ((mem_buildInitialSourcePlan_labels C K x).mpr (Or.inr ⟨t, old, parent⟩))
      refine Or.inl ⟨t, htL, htK, ?_⟩
      rw [ItemDomainLists.baseTransition, htrans]
      let y := sourceParentUse t
      have hy : y ∈ sourceMainUses C t ++ sourceBackgroundUses C t :=
        List.mem_append_left _ (List.mem_cons_self ..)
      have key : (y.sign, y.label) = x := parent
      have hU : U ∈ C.labelDomains (y.sign, y.label) ++ C.useDomains y := by
        exact List.mem_append_left _ (key.symm ▸ hUx)
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨y, hy, hU⟩)
  · exact newUse_charges_baseItem C X huse hlabel htrans hyL hyK (List.mem_append_right _ hUy)

#print axioms initialSourcePlan_newItemDomains_exists

end Hilbert16.OrdinaryPacketPackages
