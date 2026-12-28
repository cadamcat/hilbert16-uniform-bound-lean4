import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedPreparedEvaluationMap
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.BackgroundTransitionUsesBudget
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.CanonicalRoom
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.RoomCut
import Hilbert16.Retest.FormalArray
/-!
# The displayed source request fits item by item

Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,288–354.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-! ### Auxiliary definitions

Items of a request, single-item requests, and the domains each item generates. The displayed
collections (uses, labels, transitions) of a request are unions over its items, so a
collection of a larger request is contained in the collections of the items it adds. -/

section DpfHelpers

/-- A transition with the same sign, band and prefix as `t`, at budget `B ≥ t.budget`. -/
private def dpfDomT (t t' : TransitionRequest m) : Prop :=
  ∃ B : ℝ, t.budget ≤ B ∧ t' = { t with budget := B }

/-- Request domination: labels and domain uses are kept literally, transitions are kept at
the same sign, band and prefix with no smaller budget. -/
private def dpfDom (Q Q' : PacketRequest m n k b) : Prop :=
  Q.labels ⊆ Q'.labels ∧ (∀ u ∈ Q.domainUses, u ∈ Q'.domainUses) ∧
    ∀ t ∈ Q.transitions, ∃ t' ∈ Q'.transitions, dpfDomT t t'

/-- The truncations of a tree at budget `M` are finite sets of children below `max 0 M + 1`. -/
private theorem dpf_terms_iff {T : PacketTree m n b} {s : Bool} {j : Fin m} {α : Space j.val}
    {M a : ℝ} :
    a ∈ (sourcePrefixTruncation T s j α M).terms ↔ a ∈ T.children s j α ∧ a < max 0 M + 1 :=
  (sourcePrefixTruncation T s j α M).exact_terms a

private theorem dpf_terms_mono {T : PacketTree m n b} {s : Bool} {j : Fin m} {α : Space j.val}
    {M M' : ℝ} (h : M ≤ M') :
    (sourcePrefixTruncation T s j α M).terms ⊆ (sourcePrefixTruncation T s j α M').terms := by
  intro a ha
  rw [dpf_terms_iff] at ha ⊢
  have hc : max 0 M + 1 ≤ max 0 M' + 1 := by
    have := max_le_max (le_refl (0 : ℝ)) h
    linarith
  exact ⟨ha.1, lt_of_lt_of_le ha.2 hc⟩

private theorem dpfDomT_self (t : TransitionRequest m) : dpfDomT t t :=
  ⟨t.budget, le_rfl, rfl⟩

private theorem dpf_fixed_open (C : PacketCore Tag F n b) : IsOpen (displayedFixedRoomSet C) := by
  have hreal : Continuous (fun z : ComplexSpace n => fun j => (z j).re) :=
    continuous_pi fun j => Complex.continuous_re.comp (continuous_apply j)
  exact (C.ordinaryDomain_open.preimage hreal).inter Metric.isOpen_ball

private theorem dpf_fixed_germ (C : PacketCore Tag F n b) :
    (fun j => (b j : ℂ)) ∈ displayedFixedRoomSet C :=
  ⟨by simpa only [Set.mem_preimage, Complex.ofReal_re] using C.ordinary_contains,
    Metric.mem_ball_self one_pos⟩

/-- Ordinary room used as a placeholder by the single-item requests. The collections
of uses, labels and transitions do not read it. -/
private def dpfRoom (C : PacketCore Tag F n b) : OrdinaryRoom n b :=
  canonicalRoom (displayedFixedRoomSet C) (dpf_fixed_open C) (dpf_fixed_germ C)

/-- The request with no items. -/
private def dpfEmpty (C : PacketCore Tag F n b) : PacketRequest m n k b :=
  PacketRequest.empty (dpfRoom C)

/-- An item of a request: a label pair, a domain use, or a transition request. -/
private abbrev DpfItem (m : ℕ) := (Bool × PacketLabel m) ⊕ (PacketDomainUse m ⊕ TransitionRequest m)

/-- The request with exactly one item. -/
private def dpfItemReq (C : PacketCore Tag F n b) : DpfItem m → PacketRequest m n k b
  | .inl x => { dpfEmpty C with labels := {x} }
  | .inr (.inl u) => { dpfEmpty C with domainUses := [u] }
  | .inr (.inr t) => { dpfEmpty C with transitions := [t] }

/-- The item belongs to the request. -/
private def dpfIn (Q : PacketRequest m n k b) : DpfItem m → Prop
  | .inl x => x ∈ Q.labels
  | .inr (.inl u) => u ∈ Q.domainUses
  | .inr (.inr t) => t ∈ Q.transitions

/-- The item of a later request is new beyond the earlier one. -/
private def dpfNew (R R' : PacketRequest m n k b) : DpfItem m → Prop
  | .inl x => x ∈ R'.labels ∧ x ∉ R.labels
  | .inr (.inl u) => u ∈ R'.domainUses ∧ u ∉ R.domainUses
  | .inr (.inr t) => t ∈ R'.transitions ∧ t ∉ R.transitions

private theorem dpfDom_empty (C : PacketCore Tag F n b) (Q : PacketRequest m n k b) :
    dpfDom (dpfEmpty C) Q :=
  ⟨by simp [dpfEmpty, PacketRequest.empty], by simp [dpfEmpty, PacketRequest.empty],
    by simp [dpfEmpty, PacketRequest.empty]⟩

private theorem dpfDom_item (C : PacketCore Tag F n b) {Q : PacketRequest m n k b} {i : DpfItem m}
    (hi : dpfIn Q i) : dpfDom (dpfItemReq C i) Q := by
  rcases i with x | u | t
  · refine ⟨?_, by simp [dpfItemReq, dpfEmpty, PacketRequest.empty], by simp [dpfItemReq, dpfEmpty, PacketRequest.empty]⟩
    intro y hy
    simp only [dpfItemReq, dpfEmpty, PacketRequest.empty, Finset.mem_singleton] at hy
    subst hy
    exact hi
  · refine ⟨by simp [dpfItemReq, dpfEmpty, PacketRequest.empty], ?_,
      by simp [dpfItemReq, dpfEmpty, PacketRequest.empty]⟩
    intro v hv
    simp only [dpfItemReq, dpfEmpty, PacketRequest.empty, List.mem_singleton] at hv
    subst hv
    exact hi
  · refine ⟨by simp [dpfItemReq, dpfEmpty, PacketRequest.empty],
      by simp [dpfItemReq, dpfEmpty, PacketRequest.empty], ?_⟩
    intro s hs
    simp only [dpfItemReq, dpfEmpty, PacketRequest.empty, List.mem_singleton] at hs
    subst hs
    exact ⟨s, hi, dpfDomT_self s⟩

private theorem dpf_transitionUses_mono (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    {t t' : TransitionRequest m} (h : dpfDomT t t') :
    transitionUses F C γ scaleCoeff t ⊆ transitionUses F C γ scaleCoeff t' := by
  obtain ⟨B, hB, rfl⟩ := h
  intro z hz
  unfold transitionUses at hz ⊢
  rcases List.mem_cons.mp hz with rfl | hz
  · exact List.mem_cons.mpr (Or.inl rfl)
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
    refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, ?_, rfl⟩)
    exact Finset.mem_toList.mpr (dpf_terms_mono hB (Finset.mem_toList.mp ha))

private theorem dpf_bg_mono (C : PacketCore Tag F n b) (γ : Space m)
    {t t' : TransitionRequest m} (h : dpfDomT t t') :
    backgroundTransitionUses C γ t ⊆ backgroundTransitionUses C γ t' := by
  obtain ⟨B, hB, rfl⟩ := h
  intro z hz
  exact backgroundTransitionUses_budget_mono C γ t hB hz

private theorem dpf_mem_ST (C : PacketCore Tag F n b) (γ : Space m) (Q : PacketRequest m n k b)
    (z : TransitionRequest m) :
    z ∈ displayedSourceTransitions C γ Q ↔
      z ∈ Q.transitions ∨ ∃ s ∈ Q.transitions,
        z = { s with budget := max 0 s.budget + displayedTransitionDepth C γ s } := by
  unfold displayedSourceTransitions
  rw [List.mem_append, List.mem_map]
  constructor
  · rintro (h | ⟨s, hs, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨s, hs, rfl⟩
  · rintro (h | ⟨s, hs, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨s, hs, rfl⟩

private theorem dpf_deep_domT (C : PacketCore Tag F n b) (γ : Space m) {s s' : TransitionRequest m}
    (h : dpfDomT s s') :
    dpfDomT { s with budget := max 0 s.budget + displayedTransitionDepth C γ s }
      { s' with budget := max 0 s'.budget + displayedTransitionDepth C γ s' } := by
  obtain ⟨B, hB, rfl⟩ := h
  refine ⟨max 0 B + displayedTransitionDepth C γ { s with budget := B }, ?_, rfl⟩
  have h1 : displayedTransitionDepth C γ { s with budget := B } =
      displayedTransitionDepth C γ s := rfl
  show max 0 s.budget + displayedTransitionDepth C γ s ≤
    max 0 B + displayedTransitionDepth C γ { s with budget := B }
  rw [h1]
  have := max_le_max (le_refl (0 : ℝ)) hB
  linarith

private theorem dpf_BU_mono (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    {Q Q' : PacketRequest m n k b} (h : dpfDom Q Q') :
    displayedBaseUses F C γ scaleCoeff Q ⊆ displayedBaseUses F C γ scaleCoeff Q' := by
  obtain ⟨-, hu, ht⟩ := h
  intro z hz
  unfold displayedBaseUses at hz ⊢
  rcases List.mem_append.mp hz with hz | hz
  · rcases List.mem_append.mp hz with hz | hz
    · rcases List.mem_append.mp hz with hz | hz
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (hu z hz)))
      · obtain ⟨t, ht₁, hz⟩ := List.mem_flatMap.mp hz
        obtain ⟨t', ht', hd⟩ := ht t ht₁
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨t', ht', dpf_transitionUses_mono C γ scaleCoeff hd hz⟩)))
    · obtain ⟨t, ht₁, hz⟩ := List.mem_flatMap.mp hz
      rcases (dpf_mem_ST C γ _ t).mp ht₁ with ht₂ | ⟨s, hs, rfl⟩
      · obtain ⟨t', ht', hd⟩ := ht t ht₂
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨t', (dpf_mem_ST C γ _ t').mpr (Or.inl ht'),
            dpf_bg_mono C γ hd hz⟩))
      · obtain ⟨s', hs', hd⟩ := ht s hs
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨{ s' with budget := max 0 s'.budget + displayedTransitionDepth C γ s' }, (dpf_mem_ST C γ _ _).mpr (Or.inr ⟨s', hs', rfl⟩),
            dpf_bg_mono C γ (dpf_deep_domT C γ hd) hz⟩))
  · exact List.mem_append_right _ hz

end DpfHelpers

section DpfGenerated

open scoped Topology

/-- The budget-raised transition. -/
private theorem dpfDomT_budget (t : TransitionRequest m) {B : ℝ} (hB : t.budget ≤ B) :
    dpfDomT t { t with budget := B } :=
  ⟨B, hB, rfl⟩

/-- The domains that the window of a transition lists: the coefficient domains of the terminal
children of the base core below the budget, in both the primitive and the background trees. -/
private def dpfWindow (C : PacketCore Tag F n b) (t : TransitionRequest m) :
    List (Set (ComplexSpace n)) :=
  ((sourcePrefixTruncation C.tree t.sign t.band t.prefixValues t.budget).terms.toList.flatMap
      fun a => PacketRequest.labelTerminalDomains C
        (t.sign, PacketLabel.child t.band t.prefixValues a)) ++
    (List.finRange m).flatMap fun l => (List.finRange m).flatMap fun j =>
      [true, false].flatMap fun sg =>
        ((sourcePrefixTruncation (C.backgroundAtlas l).tree sg j 0 t.budget).terms.toList.flatMap
          fun a => PacketRequest.labelTerminalDomains C (sg, PacketLabel.child j 0 a))

private theorem dpf_window_mono (C : PacketCore Tag F n b) {t t' : TransitionRequest m}
    (h : dpfDomT t t') : dpfWindow C t ⊆ dpfWindow C t' := by
  obtain ⟨B, hB, rfl⟩ := h
  intro U hU
  unfold dpfWindow at hU ⊢
  rcases List.mem_append.mp hU with hU | hU
  · refine List.mem_append_left _ ?_
    obtain ⟨a, ha, hU⟩ := List.mem_flatMap.mp hU
    exact List.mem_flatMap.mpr ⟨a, Finset.mem_toList.mpr (dpf_terms_mono hB
      (Finset.mem_toList.mp ha)), hU⟩
  · refine List.mem_append_right _ ?_
    obtain ⟨l, hl, hU⟩ := List.mem_flatMap.mp hU
    obtain ⟨j, hj, hU⟩ := List.mem_flatMap.mp hU
    obtain ⟨sg, hs, hU⟩ := List.mem_flatMap.mp hU
    obtain ⟨a, ha, hU⟩ := List.mem_flatMap.mp hU
    exact List.mem_flatMap.mpr ⟨l, hl, List.mem_flatMap.mpr ⟨j, hj,
      List.mem_flatMap.mpr ⟨sg, hs, List.mem_flatMap.mpr ⟨a,
        Finset.mem_toList.mpr (dpf_terms_mono hB (Finset.mem_toList.mp ha)), hU⟩⟩⟩⟩

private theorem dpf_MU_mono (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    {Q Q' : PacketRequest m n k b} (h : dpfDom Q Q') :
    displayedMainUses F C γ scaleCoeff Q ⊆ displayedMainUses F C γ scaleCoeff Q' := by
  intro u used
  rcases List.mem_append.mp used with base | announced
  · exact List.mem_append_left _ (dpf_BU_mono C γ scaleCoeff h base)
  · obtain ⟨x, hx, fromX⟩ := List.mem_flatMap.mp announced
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,
      Finset.mem_toList.mpr (h.1 (Finset.mem_toList.mp hx)), fromX⟩)

private theorem dpf_outputLabels_mono (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    {Q Q' : PacketRequest m n k b} (h : dpfDom Q Q') :
    displayedOutputLabels F C γ scaleCoeff Q ⊆ displayedOutputLabels F C γ scaleCoeff Q' := by
  intro x listed
  rcases Finset.mem_union.mp listed with label | transition
  · rcases Finset.mem_union.mp label with announced | fixed
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (h.1 announced))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ fixed)
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp transition)
    obtain ⟨t', ht', B, _, rfl⟩ := h.2.2 t ht
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨{ t with budget := B }, ht', rfl⟩))

private theorem dpf_SL_mono (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    {Q Q' : PacketRequest m n k b} (h : dpfDom Q Q') :
    displayedSourceLabels F C γ scaleCoeff Q ⊆ displayedSourceLabels F C γ scaleCoeff Q' := by
  classical
  intro x listed
  have output := dpf_outputLabels_mono C γ scaleCoeff h
  rcases Finset.mem_union.mp listed with direct | factor
  · exact Finset.mem_union_left _ (output direct)
  · obtain ⟨y, hy, fromY⟩ := Finset.mem_biUnion.mp factor
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, output hy, fromY⟩)

private theorem dpf_SU_mono (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    {Q Q' : PacketRequest m n k b} (h : dpfDom Q Q') :
    displayedSourceUses F C γ scaleCoeff Q ⊆ displayedSourceUses F C γ scaleCoeff Q' := by
  intro u used
  rcases List.mem_append.mp used with main | extra
  · exact List.mem_append_left _ (dpf_MU_mono C γ scaleCoeff h main)
  · rcases List.mem_append.mp extra with factors | terminal
    · rcases List.mem_append.mp factors with labels | occurrences
      · obtain ⟨x, hx, factor⟩ := List.mem_flatMap.mp labels
        exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨x, Finset.mem_toList.mpr
            (dpf_outputLabels_mono C γ scaleCoeff h (Finset.mem_toList.mp hx)), factor⟩)))
      · obtain ⟨v, hv, factor⟩ := List.mem_flatMap.mp occurrences
        exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨v, dpf_MU_mono C γ scaleCoeff h hv, factor⟩)))
    · exact List.mem_append_right _ (List.mem_append_right _ terminal)

private theorem dpf_RU_mono (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    {Q Q' : PacketRequest m n k b} (h : dpfDom Q Q') :
    displayedRoomUses F C γ scaleCoeff Q ⊆ displayedRoomUses F C γ scaleCoeff Q' := by
  intro u used
  rcases List.mem_append.mp used with source | label
  · exact List.mem_append_left _ (dpf_SU_mono C γ scaleCoeff h source)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp label
    exact List.mem_append_right _ (List.mem_map.mpr
      ⟨x, Finset.mem_toList.mpr (dpf_outputLabels_mono C γ scaleCoeff h (Finset.mem_toList.mp hx)), rfl⟩)

private theorem dpf_ST_dom (C : PacketCore Tag F n b) (γ : Space m)
    {Q Q' : PacketRequest m n k b} (h : dpfDom Q Q') :
    ∀ z ∈ displayedSourceTransitions C γ Q, ∃ z' ∈ displayedSourceTransitions C γ Q',
      dpfDomT z z' := by
  intro z hz
  rcases (dpf_mem_ST C γ Q z).mp hz with hz | ⟨s, hs, rfl⟩
  · obtain ⟨z', hz', hd⟩ := h.2.2 z hz
    exact ⟨z', (dpf_mem_ST C γ Q' z').mpr (Or.inl hz'), hd⟩
  · obtain ⟨s', hs', hd⟩ := h.2.2 s hs
    exact ⟨{ s' with budget := max 0 s'.budget + displayedTransitionDepth C γ s' },
      (dpf_mem_ST C γ Q' _).mpr (Or.inr ⟨s', hs', rfl⟩), dpf_deep_domT C γ hd⟩

/-- The extra factor transitions have the original parent's depth, with
no further call to the deepening operation. Source: 04-calculus.tex:291–306,315–346. -/
private def dpfAllTransitions (C : PacketCore Tag F n b) (γ : Space m) (Q : PacketRequest m n k b) :=
  displayedSourceTransitions C γ Q ++ Q.transitions.flatMap (displayedFactorTransitions C γ)

/-- Increasing a budget preserves the Taylor factors, and increases the
budget at every retained prefix. Source: 04-calculus.tex:291–306,315–346. -/
private theorem dpf_all_dom (C : PacketCore Tag F n b) (γ : Space m)
    {Q Q' : PacketRequest m n k b} (h : dpfDom Q Q') :
    ∀ z ∈ dpfAllTransitions C γ Q, ∃ z' ∈ dpfAllTransitions C γ Q', dpfDomT z z' := by
  intro z hz
  rcases List.mem_append.mp hz with old | extra
  · obtain ⟨t, ht, hd⟩ := dpf_ST_dom C γ h z old
    exact ⟨t, List.mem_append_left _ ht, hd⟩
  obtain ⟨s, hs, hf⟩ := List.mem_flatMap.mp extra
  obtain ⟨_, hs', B, hB, rfl⟩ := h.2.2 s hs
  have le : max 0 s.budget + displayedTransitionDepth C γ s ≤
      max 0 B + displayedTransitionDepth C γ s :=
    add_le_add (max_le_max le_rfl hB) le_rfl
  rcases List.mem_cons.mp hf with rfl | hf
  · exact ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨_, hs', List.mem_cons_self⟩), _, le, rfl⟩
  · obtain ⟨f, hfactor, rfl⟩ := List.mem_map.mp hf
    exact ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨_, hs', List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f, hfactor, rfl⟩)⟩), _, le, rfl⟩

/-- The domains generated by a request: the ball radii of its room uses, the terminal coefficient
domains and base lists of its labels and uses, and the base lists and window domains of its
transitions. -/
private def dpfGen (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (Q : PacketRequest m n k b) : List (Set (ComplexSpace n)) :=
  (displayedRoomUses F C γ scaleCoeff Q).map (fun u =>
      Metric.ball (fun j => (b j : ℂ)) (displayedUseRadius F C γ scaleCoeff scaleRep u)) ++
    (displayedSourceLabels F C γ scaleCoeff Q).toList.flatMap (fun x =>
      PacketRequest.labelTerminalDomains C x ++ C.labelDomains x) ++
    (displayedSourceUses F C γ scaleCoeff Q).flatMap (fun u =>
      PacketRequest.labelTerminalDomains C (u.sign, u.label) ++ C.useDomains u) ++
    (dpfAllTransitions C γ Q).flatMap (fun t => C.transitionDomains t ++ dpfWindow C t)

private theorem dpfGen_mono (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {Q Q' : PacketRequest m n k b} (h : dpfDom Q Q') :
    ∀ U ∈ dpfGen C γ scaleCoeff scaleRep Q, U ∈ dpfGen C γ scaleCoeff scaleRep Q' := by
  intro U hU
  unfold dpfGen at hU ⊢
  rcases List.mem_append.mp hU with hU | hU
  · rcases List.mem_append.mp hU with hU | hU
    · rcases List.mem_append.mp hU with hU | hU
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hU
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨u, dpf_RU_mono C γ scaleCoeff h hu, rfl⟩)))
      · obtain ⟨x, hx, hU⟩ := List.mem_flatMap.mp hU
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨x, Finset.mem_toList.mpr
            (dpf_SL_mono C γ scaleCoeff h (Finset.mem_toList.mp hx)), hU⟩)))
    · obtain ⟨u, hu, hU⟩ := List.mem_flatMap.mp hU
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨u, dpf_SU_mono C γ scaleCoeff h hu, hU⟩))
  · obtain ⟨t, ht, hU⟩ := List.mem_flatMap.mp hU
    obtain ⟨t', ht', B, hB, rfl⟩ := dpf_all_dom C γ h t ht
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, ht', ?_⟩)
    rcases List.mem_append.mp hU with hU | hU
    · exact List.mem_append_left _ (C.transitionDomains_budget t B U hB hU)
    · exact List.mem_append_right _ (dpf_window_mono C (dpfDomT_budget t hB) hU)

private theorem dpf_radius_pos (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (u : PacketDomainUse m) : 0 < displayedUseRadius F C γ scaleCoeff scaleRep u := by
  unfold displayedUseRadius
  exact div_pos (canonicalRadius_pos (displayedTerminalUseDomain_open F C γ scaleCoeff scaleRep u)
    (contains_germ_displayedTerminalUseDomain F C γ scaleCoeff scaleRep u)) (by norm_num)

private theorem dpf_labelTerminal_nhds (C : PacketCore Tag F n b) (x : Bool × PacketLabel m) :
    ∀ U ∈ PacketRequest.labelTerminalDomains C x, U ∈ 𝓝 (fun j => (b j : ℂ)) := by
  intro U hU
  unfold PacketRequest.labelTerminalDomains at hU
  split_ifs at hU with h
  · rw [List.mem_singleton] at hU
    subst hU
    exact (C.coefficient x.1 (x.2.terminalExponent h)).domain_open.mem_nhds
      (C.coefficient x.1 (x.2.terminalExponent h)).contains_germ
  · cases hU

private theorem dpf_window_nhds (C : PacketCore Tag F n b) (t : TransitionRequest m) :
    ∀ U ∈ dpfWindow C t, U ∈ 𝓝 (fun j => (b j : ℂ)) := by
  intro U hU
  unfold dpfWindow at hU
  rcases List.mem_append.mp hU with hU | hU
  · obtain ⟨a, -, hU⟩ := List.mem_flatMap.mp hU
    exact dpf_labelTerminal_nhds C _ U hU
  · obtain ⟨l, -, hU⟩ := List.mem_flatMap.mp hU
    obtain ⟨j, -, hU⟩ := List.mem_flatMap.mp hU
    obtain ⟨sg, -, hU⟩ := List.mem_flatMap.mp hU
    obtain ⟨a, -, hU⟩ := List.mem_flatMap.mp hU
    exact dpf_labelTerminal_nhds C _ U hU

private theorem dpfGen_nhds (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (Q : PacketRequest m n k b) :
    ∀ U ∈ dpfGen C γ scaleCoeff scaleRep Q, U ∈ 𝓝 (fun j => (b j : ℂ)) := by
  intro U hU
  unfold dpfGen at hU
  rcases List.mem_append.mp hU with hU | hU
  · rcases List.mem_append.mp hU with hU | hU
    · rcases List.mem_append.mp hU with hU | hU
      · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hU
        exact Metric.ball_mem_nhds _ (dpf_radius_pos C γ scaleCoeff scaleRep u)
      · obtain ⟨x, -, hx⟩ := List.mem_flatMap.mp hU
        rcases List.mem_append.mp hx with hx | hx
        · exact dpf_labelTerminal_nhds C x U hx
        · exact C.labelDomains_nhds x U hx
    · obtain ⟨u, -, hu⟩ := List.mem_flatMap.mp hU
      rcases List.mem_append.mp hu with hu | hu
      · exact dpf_labelTerminal_nhds C _ U hu
      · exact C.useDomains_nhds u U hu
  · obtain ⟨t, -, hU⟩ := List.mem_flatMap.mp hU
    rcases List.mem_append.mp hU with hU | hU
    · exact C.transitionDomains_nhds t U hU
    · exact dpf_window_nhds C t U hU

end DpfGenerated

section DpfDecomposition

/-- Base uses of a request come from the empty request or from one of its items. -/
private theorem dpf_dec_BU (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (Q : PacketRequest m n k b) {z : PacketDomainUse m}
    (hz : z ∈ displayedBaseUses F C γ scaleCoeff Q) :
    z ∈ displayedBaseUses F C γ scaleCoeff (dpfEmpty C) ∨
      ∃ i : DpfItem m, dpfIn Q i ∧ z ∈ displayedBaseUses F C γ scaleCoeff (dpfItemReq C i) := by
  unfold displayedBaseUses at hz ⊢
  rcases List.mem_append.mp hz with hz | hz
  · rcases List.mem_append.mp hz with hz | hz
    · rcases List.mem_append.mp hz with hz | hz
      · exact Or.inr ⟨.inr (.inl z), hz, List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_singleton.mpr rfl)))⟩
      · obtain ⟨t, ht, hz⟩ := List.mem_flatMap.mp hz
        exact Or.inr ⟨.inr (.inr t), ht, List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, List.mem_singleton.mpr rfl, hz⟩)))⟩
    · obtain ⟨t, ht, hz⟩ := List.mem_flatMap.mp hz
      rcases (dpf_mem_ST C γ Q t).mp ht with ht | ⟨s, hs, rfl⟩
      · refine Or.inr ⟨.inr (.inr t), ht, List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨t, (dpf_mem_ST C γ _ t).mpr (Or.inl (List.mem_singleton.mpr rfl)),
            hz⟩))⟩
      · exact Or.inr ⟨.inr (.inr s), hs, List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨_, (dpf_mem_ST C γ _ _).mpr
            (Or.inr ⟨s, List.mem_singleton.mpr rfl, rfl⟩), hz⟩))⟩
  · exact Or.inl (List.mem_append_right _ hz)

/-- Main uses come from the empty request or from one of its items. -/
private theorem dpf_dec_MU (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (Q : PacketRequest m n k b) {u : PacketDomainUse m}
    (used : u ∈ displayedMainUses F C γ scaleCoeff Q) :
    u ∈ displayedMainUses F C γ scaleCoeff (dpfEmpty C) ∨
      ∃ i : DpfItem m, dpfIn Q i ∧ u ∈ displayedMainUses F C γ scaleCoeff (dpfItemReq C i) := by
  rcases List.mem_append.mp used with base | announced
  · rcases dpf_dec_BU C γ scaleCoeff Q base with old | ⟨i, hi, fromI⟩
    · exact Or.inl (List.mem_append_left _ old)
    · exact Or.inr ⟨i, hi, List.mem_append_left _ fromI⟩
  · obtain ⟨x, hx, fromX⟩ := List.mem_flatMap.mp announced
    exact Or.inr ⟨.inl x, Finset.mem_toList.mp hx, List.mem_append_right _
      (List.mem_flatMap.mpr ⟨x, Finset.mem_toList.mpr (Finset.mem_singleton_self x), fromX⟩)⟩

/-- An output label comes from the fixed inventory, an announced label or a transition parent. -/
private theorem dpf_dec_outputLabel (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (Q : PacketRequest m n k b) {x : Bool × PacketLabel m}
    (listed : x ∈ displayedOutputLabels F C γ scaleCoeff Q) :
    x ∈ displayedOutputLabels F C γ scaleCoeff (dpfEmpty C) ∨
      ∃ i : DpfItem m, dpfIn Q i ∧ x ∈ displayedOutputLabels F C γ scaleCoeff (dpfItemReq C i) := by
  rcases Finset.mem_union.mp listed with label | transition
  · rcases Finset.mem_union.mp label with announced | fixed
    · exact Or.inr ⟨.inl x, announced, Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_singleton_self x))⟩
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _ fixed))
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp transition)
    exact Or.inr ⟨.inr (.inr t), ht, Finset.mem_union_right _
      (List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_singleton_self t)))⟩

/-- A native source label is an output label or one of its fixed native factors. -/
private theorem dpf_dec_SL (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (Q : PacketRequest m n k b) {x : Bool × PacketLabel m}
    (listed : x ∈ displayedSourceLabels F C γ scaleCoeff Q) :
    x ∈ displayedSourceLabels F C γ scaleCoeff (dpfEmpty C) ∨
      ∃ i : DpfItem m, dpfIn Q i ∧ x ∈ displayedSourceLabels F C γ scaleCoeff (dpfItemReq C i) := by
  rcases Finset.mem_union.mp listed with output | native
  · rcases dpf_dec_outputLabel C γ scaleCoeff Q output with fixed | ⟨i, hi, fromI⟩
    · exact Or.inl (Finset.mem_union_left _ fixed)
    · exact Or.inr ⟨i, hi, Finset.mem_union_left _ fromI⟩
  · obtain ⟨y, selected, factor⟩ := Finset.mem_biUnion.mp native
    rcases dpf_dec_outputLabel C γ scaleCoeff Q selected with fixed | ⟨i, hi, fromI⟩
    · exact Or.inl (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, fixed, factor⟩))
    · exact Or.inr ⟨i, hi, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, fromI, factor⟩)⟩

/-- All source uses come from the fixed inventory or a single caller item. -/
private theorem dpf_dec_SU (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (Q : PacketRequest m n k b) {u : PacketDomainUse m}
    (used : u ∈ displayedSourceUses F C γ scaleCoeff Q) :
    u ∈ displayedSourceUses F C γ scaleCoeff (dpfEmpty C) ∨
      ∃ i : DpfItem m, dpfIn Q i ∧ u ∈ displayedSourceUses F C γ scaleCoeff (dpfItemReq C i) := by
  rcases List.mem_append.mp used with main | extra
  · rcases dpf_dec_MU C γ scaleCoeff Q main with fixed | ⟨i, hi, fromI⟩
    · exact Or.inl (List.mem_append_left _ fixed)
    · exact Or.inr ⟨i, hi, List.mem_append_left _ fromI⟩
  · rcases List.mem_append.mp extra with factors | terminal
    · rcases List.mem_append.mp factors with labels | occurrences
      · obtain ⟨x, hx, factor⟩ := List.mem_flatMap.mp labels
        rcases dpf_dec_outputLabel C γ scaleCoeff Q (Finset.mem_toList.mp hx) with fixed | ⟨i, hi, fromI⟩
        · exact Or.inl (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨x, Finset.mem_toList.mpr fixed, factor⟩))))
        · exact Or.inr ⟨i, hi, List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨x, Finset.mem_toList.mpr fromI, factor⟩)))⟩
      · obtain ⟨v, hv, factor⟩ := List.mem_flatMap.mp occurrences
        rcases dpf_dec_MU C γ scaleCoeff Q hv with fixed | ⟨i, hi, fromI⟩
        · exact Or.inl (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨v, fixed, factor⟩))))
        · exact Or.inr ⟨i, hi, List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨v, fromI, factor⟩)))⟩
    · exact Or.inl (List.mem_append_right _ (List.mem_append_right _ terminal))

/-- Room uses come from the fixed inventory or a single caller item. -/
private theorem dpf_dec_RU (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (Q : PacketRequest m n k b) {u : PacketDomainUse m}
    (used : u ∈ displayedRoomUses F C γ scaleCoeff Q) :
    u ∈ displayedRoomUses F C γ scaleCoeff (dpfEmpty C) ∨
      ∃ i : DpfItem m, dpfIn Q i ∧ u ∈ displayedRoomUses F C γ scaleCoeff (dpfItemReq C i) := by
  rcases List.mem_append.mp used with source | label
  · rcases dpf_dec_SU C γ scaleCoeff Q source with fixed | ⟨i, hi, fromI⟩
    · exact Or.inl (List.mem_append_left _ fixed)
    · exact Or.inr ⟨i, hi, List.mem_append_left _ fromI⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp label
    rcases dpf_dec_outputLabel C γ scaleCoeff Q (Finset.mem_toList.mp hx) with fixed | ⟨i, hi, fromI⟩
    · exact Or.inl (List.mem_append_right _ (List.mem_map_of_mem (Finset.mem_toList.mpr fixed)))
    · exact Or.inr ⟨i, hi, List.mem_append_right _ (List.mem_map_of_mem (Finset.mem_toList.mpr fromI))⟩

/-- Transitions of the displayed request are the transitions of the request, or their deepened
copies, each generated by a transition of the request. -/
private theorem dpf_dec_ST (C : PacketCore Tag F n b) (γ : Space m) (Q : PacketRequest m n k b)
    {z : TransitionRequest m} (hz : z ∈ displayedSourceTransitions C γ Q) :
    ∃ s : TransitionRequest m, s ∈ Q.transitions ∧
      z ∈ displayedSourceTransitions C γ (dpfItemReq C (.inr (.inr s))) := by
  rcases (dpf_mem_ST C γ Q z).mp hz with hz | ⟨s, hs, rfl⟩
  · exact ⟨z, hz, (dpf_mem_ST C γ _ z).mpr (Or.inl (List.mem_singleton.mpr rfl))⟩
  · exact ⟨s, hs, (dpf_mem_ST C γ _ _).mpr (Or.inr ⟨s, List.mem_singleton.mpr rfl, rfl⟩)⟩

/-- A transition of an item is a transition of the request that contains the item. -/
private theorem dpf_ST_of_item (C : PacketCore Tag F n b) (γ : Space m) {Q : PacketRequest m n k b}
    {s : TransitionRequest m} (hs : s ∈ Q.transitions) {z : TransitionRequest m}
    (hz : z ∈ displayedSourceTransitions C γ (dpfItemReq C (.inr (.inr s)))) :
    z ∈ displayedSourceTransitions C γ Q := by
  rcases (dpf_mem_ST C γ _ z).mp hz with hz | ⟨s', hs', rfl⟩
  · have hz' : z = s := List.mem_singleton.mp hz
    subst hz'
    exact (dpf_mem_ST C γ Q z).mpr (Or.inl hs)
  · have hs'' : s' = s := List.mem_singleton.mp hs'
    subst hs''
    exact (dpf_mem_ST C γ Q _).mpr (Or.inr ⟨s', hs, rfl⟩)

/-- All the displayed factor prefixes of one transition stay on its
own item. Source: 03-separation.tex:132–147 and 04-calculus.tex:291–306. -/
private theorem dpf_dec_all (C : PacketCore Tag F n b) (γ : Space m) (Q : PacketRequest m n k b)
    {z : TransitionRequest m} (hz : z ∈ dpfAllTransitions C γ Q) :
    ∃ s ∈ Q.transitions, z ∈ dpfAllTransitions C γ (dpfItemReq C (.inr (.inr s))) := by
  rcases List.mem_append.mp hz with old | extra
  · obtain ⟨s, hs, ht⟩ := dpf_dec_ST C γ Q old
    exact ⟨s, hs, List.mem_append_left _ ht⟩
  obtain ⟨s, hs, ht⟩ := List.mem_flatMap.mp extra
  exact ⟨s, hs, List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨s, List.mem_singleton.mpr rfl, ht⟩)⟩

/-- Keeping the originating transition keeps each of its additional
prefixes. Source: 03-separation.tex:1107–1115 and 04-calculus.tex:291–306. -/
private theorem dpf_all_of_item (C : PacketCore Tag F n b) (γ : Space m)
    {Q : PacketRequest m n k b} {s : TransitionRequest m} (hs : s ∈ Q.transitions)
    {z : TransitionRequest m} (hz : z ∈ dpfAllTransitions C γ (dpfItemReq C (.inr (.inr s)))) :
    z ∈ dpfAllTransitions C γ Q := by
  rcases List.mem_append.mp hz with old | extra
  · exact List.mem_append_left _ (dpf_ST_of_item C γ hs old)
  obtain ⟨t, ht, hu⟩ := List.mem_flatMap.mp extra
  have eq : t = s := List.mem_singleton.mp ht
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, eq.symm ▸ hs, hu⟩)

end DpfDecomposition

section DpfGlue

open scoped Topology

private theorem dpf_gen_SL (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {Q : PacketRequest m n k b} {x : Bool × PacketLabel m}
    (hx : x ∈ displayedSourceLabels F C γ scaleCoeff Q) {U : Set (ComplexSpace n)}
    (hU : U ∈ PacketRequest.labelTerminalDomains C x) :
    U ∈ dpfGen C γ scaleCoeff scaleRep Q := by
  unfold dpfGen
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨x, Finset.mem_toList.mpr hx, List.mem_append_left _ hU⟩)))

private theorem dpf_gen_SL_domain (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {Q : PacketRequest m n k b} {x : Bool × PacketLabel m}
    (hx : x ∈ displayedSourceLabels F C γ scaleCoeff Q) {U : Set (ComplexSpace n)}
    (hU : U ∈ C.labelDomains x) :
    U ∈ dpfGen C γ scaleCoeff scaleRep Q := by
  unfold dpfGen
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨x, Finset.mem_toList.mpr hx, List.mem_append_right _ hU⟩)))

private theorem dpf_gen_SU_label (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {Q : PacketRequest m n k b} {u : PacketDomainUse m}
    (hu : u ∈ displayedSourceUses F C γ scaleCoeff Q) {U : Set (ComplexSpace n)}
    (hU : U ∈ PacketRequest.labelTerminalDomains C (u.sign, u.label)) :
    U ∈ dpfGen C γ scaleCoeff scaleRep Q := by
  unfold dpfGen
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨u, hu, List.mem_append_left _ hU⟩))

private theorem dpf_gen_SU_domain (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {Q : PacketRequest m n k b} {u : PacketDomainUse m}
    (hu : u ∈ displayedSourceUses F C γ scaleCoeff Q) {U : Set (ComplexSpace n)}
    (hU : U ∈ C.useDomains u) :
    U ∈ dpfGen C γ scaleCoeff scaleRep Q := by
  unfold dpfGen
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨u, hu, List.mem_append_right _ hU⟩))

private theorem dpf_gen_RU (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {Q : PacketRequest m n k b} {u : PacketDomainUse m}
    (hu : u ∈ displayedRoomUses F C γ scaleCoeff Q) :
    Metric.ball (fun j => (b j : ℂ)) (displayedUseRadius F C γ scaleCoeff scaleRep u) ∈
      dpfGen C γ scaleCoeff scaleRep Q := by
  unfold dpfGen
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨u, hu, rfl⟩)))

private theorem dpf_gen_ST (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {Q : PacketRequest m n k b} {t : TransitionRequest m}
    (ht : t ∈ dpfAllTransitions C γ Q) {U : Set (ComplexSpace n)}
    (hU : U ∈ C.transitionDomains t ++ dpfWindow C t) :
    U ∈ dpfGen C γ scaleCoeff scaleRep Q := by
  unfold dpfGen
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, hU⟩)

/-- The coefficient domain of a terminal label pair lies in its label list. -/
private theorem dpf_coeff_mem (C : PacketCore Tag F n b) (sign : Bool) (α : PacketLabel m)
    (hα : α.1 = Fin.last m) :
    (C.coefficient sign (α.terminalExponent hα)).domain ∈
      PacketRequest.labelTerminalDomains C (sign, α) := by
  unfold PacketRequest.labelTerminalDomains
  rw [dif_pos hα]
  exact List.mem_singleton.mpr rfl

/-- A new item of a later request: a fresh item of the prepared tail. -/
private theorem dpf_new_tail (p : Fin m) {R R' : PacketRequest m n k b} {i : DpfItem m}
    (hi : dpfIn (tailRequested p 0 R') i) (hold : ¬ dpfIn (tailRequested p 0 R) i) :
    dpfNew R R' i := by
  rcases i with x | u | t
  · have hR' : x ∈ R'.labels := by
      rcases Finset.mem_union.mp hi with h | h
      · exact h
      · exact absurd (Finset.mem_union.mpr (Or.inr h)) hold
    exact ⟨hR', fun hR => hold (Finset.mem_union.mpr (Or.inl hR))⟩
  · exact ⟨hi, hold⟩
  · exact ⟨hi, hold⟩

/-- Raising the budget of a single transition request dominates it. -/
private theorem dpfDom_budget_item (C : PacketCore Tag F n b) {t : TransitionRequest m} {B : ℝ}
    (hB : t.budget ≤ B) :
    dpfDom (dpfItemReq C (.inr (.inr t))) (dpfItemReq C (.inr (.inr { t with budget := B }))) := by
  refine ⟨by simp [dpfItemReq, dpfEmpty, PacketRequest.empty],
    by simp [dpfItemReq, dpfEmpty, PacketRequest.empty], ?_⟩
  intro s hs
  have hst : s = t := by simpa [dpfItemReq, dpfEmpty, PacketRequest.empty] using hs
  subst hst
  exact ⟨{ s with budget := B }, by simp [dpfItemReq, dpfEmpty, PacketRequest.empty],
    dpfDomT_budget s hB⟩

/-- Every coefficient domain in the window of a transition is open. -/
private theorem dpf_window_open (C : PacketCore Tag F n b) (t : TransitionRequest m) :
    ∀ U ∈ dpfWindow C t, IsOpen U := by
  intro U hU
  unfold dpfWindow at hU
  rcases List.mem_append.mp hU with hU | hU
  · obtain ⟨a, -, hU⟩ := List.mem_flatMap.mp hU
    exact PacketRequest.labelTerminalDomains_open C _ U hU
  · obtain ⟨l, -, hU⟩ := List.mem_flatMap.mp hU
    obtain ⟨j, -, hU⟩ := List.mem_flatMap.mp hU
    obtain ⟨sg, -, hU⟩ := List.mem_flatMap.mp hU
    obtain ⟨a, -, hU⟩ := List.mem_flatMap.mp hU
    exact PacketRequest.labelTerminalDomains_open C _ U hU

/- Sketch. Mirror the `_nhds` facts of the same lists in this file with `IsOpen`: coefficient
domains by `OrdinaryCoefficient.domain_open`, balls by `Metric.isOpen_ball`, base lists by
`ItemDomainLists.baseTransition_open`, `baseLabel_open`, `baseUse_open` and the `PacketCore`
openness laws (Blueprint/FlagCalculus/DemandItemFits.lean, PacketRealizations.lean).
source: 03-separation.tex:91–112; 04-calculus.tex:46–77.
constants: none. -/
/-- Every listed domain is open. Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
private theorem dpfGen_open (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (Q : PacketRequest m n k b) :
    ∀ U ∈ dpfGen C γ scaleCoeff scaleRep Q, IsOpen U := by
  intro U hU
  unfold dpfGen at hU
  rcases List.mem_append.mp hU with hU | hU
  · rcases List.mem_append.mp hU with hU | hU
    · rcases List.mem_append.mp hU with hU | hU
      · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hU
        exact Metric.isOpen_ball
      · obtain ⟨x, -, hx⟩ := List.mem_flatMap.mp hU
        rcases List.mem_append.mp hx with hx | hx
        · exact PacketRequest.labelTerminalDomains_open C x U hx
        · exact C.labelDomains_open x U hx
    · obtain ⟨u, -, hu⟩ := List.mem_flatMap.mp hU
      rcases List.mem_append.mp hu with hu | hu
      · exact PacketRequest.labelTerminalDomains_open C _ U hu
      · exact C.useDomains_open u U hu
  · obtain ⟨t, -, hU⟩ := List.mem_flatMap.mp hU
    rcases List.mem_append.mp hU with hU | hU
    · exact C.transitionDomains_open t U hU
    · exact dpf_window_open C t U hU

/-- The item lists: each item lists the domains generated by the single-item request. -/
private def dpfLists (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) :
    ItemDomainLists m n b where
  transition t := dpfGen C γ scaleCoeff scaleRep (dpfItemReq C (.inr (.inr t)))
  label x := dpfGen C γ scaleCoeff scaleRep (dpfItemReq C (.inl x))
  use u := dpfGen C γ scaleCoeff scaleRep (dpfItemReq C (.inr (.inl u)))
  transition_nhds _ _ hU := dpfGen_nhds C γ scaleCoeff scaleRep _ _ hU
  label_nhds _ _ hU := dpfGen_nhds C γ scaleCoeff scaleRep _ _ hU
  use_nhds _ _ hU := dpfGen_nhds C γ scaleCoeff scaleRep _ _ hU
  transition_open := fun _ => dpfGen_open C γ scaleCoeff scaleRep _
  label_open := fun _ => dpfGen_open C γ scaleCoeff scaleRep _
  use_open := fun _ => dpfGen_open C γ scaleCoeff scaleRep _
  transition_budget t B U hB hU :=
    dpfGen_mono C γ scaleCoeff scaleRep (dpfDom_budget_item C hB) U hU

/-- Witness: a new item's generated domain is a base domain of the later request. -/
private theorem dpf_witness (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R R' : PacketRequest m n k b} {i : DpfItem m} (hnew : dpfNew R R' i)
    {U : Set (ComplexSpace n)} (hU : U ∈ dpfGen C γ scaleCoeff scaleRep (dpfItemReq C i)) :
    PacketRequest.NewBaseItemDomain C (dpfLists C γ scaleCoeff scaleRep) R R' U := by
  rcases i with x | u | t
  · exact Or.inr (Or.inl ⟨x, hnew.1, hnew.2, List.mem_append_right _ hU⟩)
  · exact Or.inr (Or.inr ⟨u, hnew.1, hnew.2, List.mem_append_right _ hU⟩)
  · exact Or.inl ⟨t, hnew.1, hnew.2, List.mem_append_right _ hU⟩

end DpfGlue

section DpfFits

/-- Finite minimum of the radii of a list of uses, starting from a base value. -/
private def dpfFold (r : PacketDomainUse m → ℝ) (F0 : ℝ) (L : List (PacketDomainUse m)) : ℝ :=
  (L.map r).foldr min F0

private theorem dpfFold_le_base (r : PacketDomainUse m → ℝ) (F0 : ℝ) :
    ∀ L : List (PacketDomainUse m), dpfFold r F0 L ≤ F0
  | [] => le_rfl
  | _ :: L => (min_le_right _ _).trans (dpfFold_le_base r F0 L)

private theorem dpfFold_le_mem (r : PacketDomainUse m → ℝ) (F0 : ℝ) :
    ∀ (L : List (PacketDomainUse m)) {u : PacketDomainUse m}, u ∈ L → dpfFold r F0 L ≤ r u
  | _ :: L, u, hu => by
      rcases List.mem_cons.mp hu with rfl | hu
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (dpfFold_le_mem r F0 L hu)

private theorem le_dpfFold (r : PacketDomainUse m → ℝ) (F0 : ℝ) :
    ∀ (L : List (PacketDomainUse m)) {x : ℝ}, x ≤ F0 → (∀ u ∈ L, x ≤ r u) →
      x ≤ dpfFold r F0 L
  | [], _, hx, _ => hx
  | _ :: L, _, hx, h =>
      le_min (h _ (List.mem_cons.mpr (Or.inl rfl)))
        (le_dpfFold r F0 L hx fun u hu => h u (List.mem_cons_of_mem _ hu))

private theorem dpfFold_attained (r : PacketDomainUse m → ℝ) (F0 : ℝ) :
    ∀ L : List (PacketDomainUse m),
      dpfFold r F0 L = F0 ∨ ∃ u ∈ L, dpfFold r F0 L = r u
  | [] => Or.inl rfl
  | a :: L => by
      rcases le_total (r a) (dpfFold r F0 L) with h | h
      · exact Or.inr ⟨a, List.mem_cons.mpr (Or.inl rfl), min_eq_left h⟩
      · have hm : dpfFold r F0 (a :: L) = dpfFold r F0 L := min_eq_right h
        rcases dpfFold_attained r F0 L with h' | ⟨u, hu, h'⟩
        · exact Or.inl (hm.trans h')
        · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, hm.trans h'⟩

/-- The room radius of a request, as the finite minimum over its room uses. -/
private def dpfRad (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (Q : PacketRequest m n k b) : ℝ :=
  dpfFold (displayedUseRadius F C γ scaleCoeff scaleRep)
    (canonicalRadius b (displayedFixedRoomSet C) / 4) (displayedRoomUses F C γ scaleCoeff Q)

private theorem dpfRad_le_of_dom (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {Q Q' : PacketRequest m n k b} (h : dpfDom Q Q') :
    dpfRad C γ scaleCoeff scaleRep Q' ≤ dpfRad C γ scaleCoeff scaleRep Q := by
  unfold dpfRad
  exact le_dpfFold _ _ _ (dpfFold_le_base _ _ _)
    (fun u hu => dpfFold_le_mem _ _ _ (dpf_RU_mono C γ scaleCoeff h hu))

private theorem dpfDom_tail (p : Fin m) {R R' : PacketRequest m n k b} (h : R.Refines R') :
    dpfDom (tailRequested p 0 R) (tailRequested p 0 R') := by
  obtain ⟨hl, -, -, hd, -, -, ht, -, -, -, -, -, -, -⟩ := h
  refine ⟨fun x hx => ?_, fun u hu => hd u hu, fun t ht' => ⟨t, ht t ht', dpfDomT_self t⟩⟩
  rcases Finset.mem_union.mp hx with h1 | h1
  · exact Finset.mem_union.mpr (Or.inl (hl h1))
  · exact Finset.mem_union.mpr (Or.inr h1)

/-- A radius that drops on a later request is attained by a use of that request that the
earlier request does not have; the item generating that use is new. -/
private theorem dpfRad_new (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) (p : Fin m)
    (R R' : PacketRequest m n k b)
    (hlt : dpfRad C γ scaleCoeff scaleRep (tailRequested p 0 R') <
      dpfRad C γ scaleCoeff scaleRep (tailRequested p 0 R)) :
    ∃ v : PacketDomainUse m,
      dpfRad C γ scaleCoeff scaleRep (tailRequested p 0 R') =
        displayedUseRadius F C γ scaleCoeff scaleRep v ∧
      ∃ i : DpfItem m, dpfNew R R' i ∧
        Metric.ball (fun j => (b j : ℂ)) (displayedUseRadius F C γ scaleCoeff scaleRep v) ∈
          dpfGen C γ scaleCoeff scaleRep (dpfItemReq C i) := by
  have hbase : dpfRad C γ scaleCoeff scaleRep (tailRequested p 0 R) ≤
      canonicalRadius b (displayedFixedRoomSet C) / 4 :=
    dpfFold_le_base _ _ _
  rcases dpfFold_attained (displayedUseRadius F C γ scaleCoeff scaleRep)
    (canonicalRadius b (displayedFixedRoomSet C) / 4)
    (displayedRoomUses F C γ scaleCoeff (tailRequested p 0 R')) with heq | ⟨v, hv, heq⟩
  · have heq' : dpfRad C γ scaleCoeff scaleRep (tailRequested p 0 R') =
        canonicalRadius b (displayedFixedRoomSet C) / 4 := heq
    exfalso
    linarith
  · have heq' : dpfRad C γ scaleCoeff scaleRep (tailRequested p 0 R') =
        displayedUseRadius F C γ scaleCoeff scaleRep v := heq
    by_cases hvR : v ∈ displayedRoomUses F C γ scaleCoeff (tailRequested p 0 R)
    · exfalso
      have h1 : dpfRad C γ scaleCoeff scaleRep (tailRequested p 0 R) ≤
          displayedUseRadius F C γ scaleCoeff scaleRep v :=
        dpfFold_le_mem _ _ _ hvR
      linarith
    · rcases dpf_dec_RU C γ scaleCoeff (tailRequested p 0 R') hv with hfix | ⟨i, hi, hmem⟩
      · exfalso
        exact hvR (dpf_RU_mono C γ scaleCoeff (dpfDom_empty C _) hfix)
      · have hold : ¬ dpfIn (tailRequested p 0 R) i := fun h =>
          hvR (dpf_RU_mono C γ scaleCoeff (dpfDom_item C h) hmem)
        exact ⟨v, heq', i, dpf_new_tail p hi hold, dpf_gen_RU C γ scaleCoeff scaleRep hmem⟩

end DpfFits

section DpfClauses

private theorem dpf_clause1 (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) (p : Fin m)
    (R R' : PacketRequest m n k b) (sign : Bool) (α : PacketLabel m) (hα : α.1 = Fin.last m)
    (hNew : PacketRequest.NewLabel C
      (displayedSourceRequest F C γ scaleCoeff scaleRep (tailRequested p 0 R))
      (displayedSourceRequest F C γ scaleCoeff scaleRep (tailRequested p 0 R')) sign α) :
    PacketRequest.NewBaseItemDomain C (dpfLists C γ scaleCoeff scaleRep) R R'
      (C.coefficient sign (α.terminalExponent hα)).domain := by
  rcases hNew with ⟨hlab, hnot⟩ | ⟨u, hu, hnotu, hsu, hlu⟩ | ⟨t, ht, hnott, a, ha, hcase⟩
  · rcases dpf_dec_SL C γ scaleCoeff (tailRequested p 0 R') hlab with hfix | ⟨i, hi, hmem⟩
    · exact absurd (dpf_SL_mono C γ scaleCoeff (dpfDom_empty C (tailRequested p 0 R)) hfix) hnot
    · have hold : ¬ dpfIn (tailRequested p 0 R) i := fun h =>
        hnot (dpf_SL_mono C γ scaleCoeff (dpfDom_item C h) hmem)
      exact dpf_witness C γ scaleCoeff scaleRep (dpf_new_tail p hi hold)
        (dpf_gen_SL C γ scaleCoeff scaleRep hmem (dpf_coeff_mem C sign α hα))
  · rcases dpf_dec_SU C γ scaleCoeff (tailRequested p 0 R') hu with hfix | ⟨i, hi, hmem⟩
    · exact absurd (dpf_SU_mono C γ scaleCoeff (dpfDom_empty C (tailRequested p 0 R)) hfix) hnotu
    · have hold : ¬ dpfIn (tailRequested p 0 R) i := fun h =>
        hnotu (dpf_SU_mono C γ scaleCoeff (dpfDom_item C h) hmem)
      have hcoeff : (C.coefficient sign (α.terminalExponent hα)).domain ∈
          PacketRequest.labelTerminalDomains C (u.sign, u.label) := by
        rw [hsu, hlu]
        exact dpf_coeff_mem C sign α hα
      exact dpf_witness C γ scaleCoeff scaleRep (dpf_new_tail p hi hold)
        (dpf_gen_SU_label C γ scaleCoeff scaleRep hmem hcoeff)
  · obtain ⟨s, hs, hmem⟩ := dpf_dec_all C γ (tailRequested p 0 R') ht
    have hold : ¬ s ∈ (tailRequested p 0 R).transitions := fun h =>
      hnott (dpf_all_of_item C γ (Q := tailRequested p 0 R) h hmem)
    have hnew : dpfNew R R' (.inr (.inr s)) := ⟨hs, hold⟩
    have hwin : (C.coefficient sign (α.terminalExponent hα)).domain ∈ dpfWindow C t := by
      unfold dpfWindow
      rcases hcase with ⟨hsign, hchild, hαe⟩ | ⟨j, l, hchild, hαe⟩
      · subst hαe
        subst hsign
        exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨a,
          Finset.mem_toList.mpr (dpf_terms_iff.mpr ⟨hchild, ha⟩), dpf_coeff_mem C _ _ hα⟩)
      · subst hαe
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, List.mem_finRange l,
          List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
          List.mem_flatMap.mpr ⟨sign, by cases sign <;> simp,
            List.mem_flatMap.mpr ⟨a, Finset.mem_toList.mpr (dpf_terms_iff.mpr ⟨hchild, ha⟩),
              dpf_coeff_mem C _ _ hα⟩⟩⟩⟩)
    exact dpf_witness C γ scaleCoeff scaleRep hnew
      (dpf_gen_ST C γ scaleCoeff scaleRep hmem (List.mem_append_right _ hwin))

private theorem dpf_clause3 (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) (p : Fin m)
    (R R' : PacketRequest m n k b) (U : Set (ComplexSpace n))
    (hU : PacketRequest.NewItemDomain C
      (displayedSourceRequest F C γ scaleCoeff scaleRep (tailRequested p 0 R))
      (displayedSourceRequest F C γ scaleCoeff scaleRep (tailRequested p 0 R')) U) :
    PacketRequest.NewBaseItemDomain C (dpfLists C γ scaleCoeff scaleRep) R R' U := by
  rcases hU with ⟨t, ht, hnott, hU⟩ | ⟨x, hx, hnotx, hU⟩ | ⟨u, hu, hnotu, hU⟩
  · obtain ⟨s, hs, hmem⟩ := dpf_dec_all C γ (tailRequested p 0 R') ht
    have hold : ¬ s ∈ (tailRequested p 0 R).transitions := fun h =>
      hnott (dpf_all_of_item C γ (Q := tailRequested p 0 R) h hmem)
    have hnew : dpfNew R R' (.inr (.inr s)) := ⟨hs, hold⟩
    exact dpf_witness C γ scaleCoeff scaleRep hnew
      (dpf_gen_ST C γ scaleCoeff scaleRep hmem (List.mem_append_left _ hU))
  · rcases dpf_dec_SL C γ scaleCoeff (tailRequested p 0 R') hx with hfix | ⟨i, hi, hmem⟩
    · exact absurd (dpf_SL_mono C γ scaleCoeff (dpfDom_empty C (tailRequested p 0 R)) hfix) hnotx
    · have hold : ¬ dpfIn (tailRequested p 0 R) i := fun h =>
        hnotx (dpf_SL_mono C γ scaleCoeff (dpfDom_item C h) hmem)
      exact dpf_witness C γ scaleCoeff scaleRep (dpf_new_tail p hi hold)
        (dpf_gen_SL_domain C γ scaleCoeff scaleRep hmem hU)
  · rcases dpf_dec_SU C γ scaleCoeff (tailRequested p 0 R') hu with hfix | ⟨i, hi, hmem⟩
    · exact absurd (dpf_SU_mono C γ scaleCoeff (dpfDom_empty C (tailRequested p 0 R)) hfix) hnotu
    · have hold : ¬ dpfIn (tailRequested p 0 R) i := fun h =>
        hnotu (dpf_SU_mono C γ scaleCoeff (dpfDom_item C h) hmem)
      exact dpf_witness C γ scaleCoeff scaleRep (dpf_new_tail p hi hold)
        (dpf_gen_SU_domain C γ scaleCoeff scaleRep hmem hU)

private theorem dpf_clause4 (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) (p : Fin m)
    (R R' : PacketRequest m n k b) (hRR' : R.Refines R') (V W : Set (ComplexSpace n))
    (hV : V ⊆ R'.ordinary.larger) (hW : W ⊆ R'.ordinary.smaller) (hWV : W ⊆ V)
    (hH : ∀ U : Set (ComplexSpace n),
      PacketRequest.NewBaseItemDomain C (dpfLists C γ scaleCoeff scaleRep) R R' U →
        closure V ⊆ U) :
    (displayedSourceRequest F C γ scaleCoeff scaleRep (tailRequested p 0 R)).ordinary.larger ∩ V ⊆
        (displayedSourceRequest F C γ scaleCoeff scaleRep (tailRequested p 0 R')).ordinary.larger ∧
      (displayedSourceRequest F C γ scaleCoeff scaleRep (tailRequested p 0 R)).ordinary.smaller ∩
          W ⊆
        (displayedSourceRequest F C γ scaleCoeff scaleRep (tailRequested p 0 R')).ordinary.smaller := by
  have hdom := dpfDom_tail p hRR'
  have hmono := dpfRad_le_of_dom C γ scaleCoeff scaleRep hdom
  change ((tailRequested p 0 R).ordinary.larger ∩
      Metric.ball (fun j => (b j : ℂ)) (2 * dpfRad C γ scaleCoeff scaleRep (tailRequested p 0 R))) ∩
      V ⊆ (tailRequested p 0 R').ordinary.larger ∩
        Metric.ball (fun j => (b j : ℂ)) (2 * dpfRad C γ scaleCoeff scaleRep (tailRequested p 0 R')) ∧
    ((tailRequested p 0 R).ordinary.smaller ∩
      Metric.ball (fun j => (b j : ℂ)) (dpfRad C γ scaleCoeff scaleRep (tailRequested p 0 R))) ∩
      W ⊆ (tailRequested p 0 R').ordinary.smaller ∩
        Metric.ball (fun j => (b j : ℂ)) (dpfRad C γ scaleCoeff scaleRep (tailRequested p 0 R'))
  by_cases hEq : dpfRad C γ scaleCoeff scaleRep (tailRequested p 0 R') =
      dpfRad C γ scaleCoeff scaleRep (tailRequested p 0 R)
  · refine ⟨fun z hz => ⟨hV hz.2, ?_⟩, fun z hz => ⟨hW hz.2, ?_⟩⟩
    · rw [hEq]
      exact hz.1.2
    · rw [hEq]
      exact hz.1.2
  · have hlt : dpfRad C γ scaleCoeff scaleRep (tailRequested p 0 R') <
        dpfRad C γ scaleCoeff scaleRep (tailRequested p 0 R) :=
      lt_of_le_of_ne hmono hEq
    obtain ⟨v, hv, i, hnew, hball⟩ := dpfRad_new C γ scaleCoeff scaleRep p R R' hlt
    have hVb : closure V ⊆ Metric.ball (fun j => (b j : ℂ)) (displayedUseRadius F C γ scaleCoeff scaleRep v) :=
      hH _ (dpf_witness C γ scaleCoeff scaleRep hnew hball)
    have hVb' : V ⊆ Metric.ball (fun j => (b j : ℂ))
        (dpfRad C γ scaleCoeff scaleRep (tailRequested p 0 R')) := by
      rw [hv]
      exact subset_closure.trans hVb
    have hpos : 0 < dpfRad C γ scaleCoeff scaleRep (tailRequested p 0 R') := by
      rw [hv]
      exact dpf_radius_pos C γ scaleCoeff scaleRep v
    refine ⟨fun z hz => ⟨hV hz.2, ?_⟩, fun z hz => ⟨hW hz.2, ?_⟩⟩
    · exact Metric.ball_subset_ball (by linarith) (hVb' hz.2)
    · exact hVb' (hWV hz.2)

private theorem dpf_fits (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) (p : Fin m)
    (R R' : PacketRequest m n k b) (hRR' : R.Refines R') :
    DemandItemFits C (dpfLists C γ scaleCoeff scaleRep) R R'
      (displayedSourceRequest F C γ scaleCoeff scaleRep (tailRequested p 0 R))
      (displayedSourceRequest F C γ scaleCoeff scaleRep (tailRequested p 0 R')) := by
  refine ⟨fun sign α hα hNew => dpf_clause1 C γ scaleCoeff scaleRep p R R' sign α hα hNew,
    fun U hU _ hnot => absurd hU hnot,
    fun U hU => dpf_clause3 C γ scaleCoeff scaleRep p R R' U hU,
    fun V W hV hW hWV hH => dpf_clause4 C γ scaleCoeff scaleRep p R R' hRR' V W hV hW hWV hH⟩

end DpfClauses

/- Proof sketch. The preparation is `displayedSourceRequest` at `tailRequested p 0 R`.
Choose the lists before requests. For each input transition, label or use, list the base
terminal/core domains of every displayed item it generates and the balls
`Metric.ball (fun j => (b j : ℂ)) (displayedUseRadius F C γ scaleCoeff scaleRep u)`
of all generated room uses. Fixed generated uses occur in both preparations.
Parts 1–3 follow from the generating item and `PacketRequest.newLabel_domain_mem`.
For part 4, both source boxes are the corresponding input boxes intersected with balls of
radii `ρ` and `2ρ`, with `ρ := displayedRequestRadius`. An old generated use already cuts
the old boxes; each new generated use is attributed to a new input item, so the closure
premise puts `V` inside its listed radius ball and `W ⊆ V` there too. The fixed radius is
present in both preparations. Thus the finite minimum is idle on both intersections,
also when no new input item is added. The request room never enters a radius calculation.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,288–354. -/
/-- The preparation of the displayed monomial map at the requested part of a band-`p` tail request fits item by item on
lists chosen once.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,288–354. -/
theorem displayedPrepare_itemFits (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) (p : Fin m) :
    ∃ X : ItemDomainLists m n b, ∀ R R' : PacketRequest m n k b, R.Refines R' →
      DemandItemFits C X R R'
        ((displayedPreparedEvaluationMap F C γ scaleCoeff scaleRep).prepare (tailRequested p 0 R))
        ((displayedPreparedEvaluationMap F C γ scaleCoeff scaleRep).prepare (tailRequested p 0 R')) := by
  exact ⟨dpfLists C γ scaleCoeff scaleRep, fun R R' hRR' => dpf_fits C γ scaleCoeff scaleRep p R R' hRR'⟩

#print axioms displayedPrepare_itemFits

end Hilbert16.OwningSymbols
