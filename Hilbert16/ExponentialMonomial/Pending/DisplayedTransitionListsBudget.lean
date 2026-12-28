import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.SolvedBackgroundDomains
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.BackgroundTransitionUsesBudget
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.Retest.FormalArray
/-! # The transition lists of the displayed core grow with the budget -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {m n k : ℕ} {b : Space n}

/-- The cutoff `max 0 M + 1` of a prefix window is monotone in the budget. -/
private theorem dtlBudget_cutoff_mono {M M' : ℝ} (hM : M ≤ M') :
    max 0 M + 1 ≤ max 0 M' + 1 := by
  have h : max 0 M ≤ max 0 M' := max_le (le_max_left _ _) (le_trans hM (le_max_right _ _))
  linarith

/-- Membership in a prefix truncation: the children of the node below the cutoff `max 0 M + 1`. -/
private theorem dtlBudget_prefix_mem (T : PacketTree m n b) (sign : Bool) (j : Fin m)
    (α : Space j.val) (M a : ℝ) :
    a ∈ (sourcePrefixTruncation T sign j α M).terms ↔ a ∈ T.children sign j α ∧ a < max 0 M + 1 :=
  (sourcePrefixTruncation T sign j α M).exact_terms a

/-- A prefix truncation keeps its terms when the budget grows. -/
private theorem dtlBudget_prefix_mono (T : PacketTree m n b) (sign : Bool) (j : Fin m)
    (α : Space j.val) {M M' : ℝ} (hM : M ≤ M') {a : ℝ}
    (ha : a ∈ (sourcePrefixTruncation T sign j α M).terms) :
    a ∈ (sourcePrefixTruncation T sign j α M').terms := by
  obtain ⟨hc, hlt⟩ := (dtlBudget_prefix_mem T sign j α M a).mp ha
  exact (dtlBudget_prefix_mem T sign j α M' a).mpr
    ⟨hc, lt_of_lt_of_le hlt (dtlBudget_cutoff_mono hM)⟩

/-- The parent and truncation children of a transition are kept at a larger budget. -/
private theorem dtlBudget_transitionUses_mono {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (t : TransitionRequest m) {B : ℝ} (hB : t.budget ≤ B) {u : PacketDomainUse m}
    (hu : u ∈ transitionUses F C γ scaleCoeff t) :
    u ∈ transitionUses F C γ scaleCoeff { t with budget := B } := by
  unfold transitionUses at hu ⊢
  rcases List.mem_cons.mp hu with rfl | hu
  · exact List.mem_cons.mpr (Or.inl rfl)
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr
      ⟨a, Finset.mem_toList.mpr (dtlBudget_prefix_mono _ _ _ _ hB (Finset.mem_toList.mp ha)), rfl⟩))

/-- Children of a node strictly below a bound form a finite set. -/
private theorem dtlBudget_children_below_finite (T : PacketTree m n b) (sign : Bool) (j : Fin m)
    (α : Space j.val) (M : ℝ) :
    (T.children sign j α ∩ Set.Iio M).Finite :=
  (T.children_left_finite sign j α M).subset fun _ ha =>
    ⟨ha.1, Set.mem_Iic.mpr (Set.mem_Iio.mp ha.2).le⟩

/-- Terminal coefficient domains of the children of one node strictly below a bound. -/
private theorem dtlBudget_terminal_children_finite {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (T : PacketTree m n b) (sign : Bool) (j : Fin m)
    (α : Space j.val) (M : ℝ) :
    (⋃ a ∈ T.children sign j α ∩ Set.Iio M,
      if h : (PacketLabel.child j α a).1 = Fin.last m then
        {(C.coefficient sign ((PacketLabel.child j α a).terminalExponent h)).domain}
      else
        ∅).Finite :=
  (dtlBudget_children_below_finite T sign j α M).biUnion fun a _ => by
    by_cases h : (PacketLabel.child j α a).1 = Fin.last m
    · rw [dite_eq_left h]
      exact Set.finite_singleton _
    · rw [dite_eq_right h]
      exact Set.finite_empty

/-- Terminal coefficient domains of the zero-prefix children of every background tree, strictly
below a bound. -/
private theorem dtlBudget_background_children_finite {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (M : ℝ) :
    (⋃ (sign : Bool) (j : Fin m) (l : Fin m),
      ⋃ a ∈ (C.backgroundAtlas l).tree.children sign j 0 ∩ Set.Iio M,
        if h : (PacketLabel.child j 0 a).1 = Fin.last m then
          {(C.coefficient sign ((PacketLabel.child j 0 a).terminalExponent h)).domain}
        else
          ∅).Finite := by
  refine Set.finite_iUnion fun sign => ?_
  refine Set.finite_iUnion fun j => ?_
  refine Set.finite_iUnion fun l => ?_
  exact dtlBudget_terminal_children_finite C (C.backgroundAtlas l).tree sign j 0 M

/-- The terminal coefficient domains of the window of a transition form a finite set. -/
private theorem dtlBudget_window_finite {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (t : TransitionRequest m) :
    {U : Set (ComplexSpace n) | ∃ (sign : Bool) (α : PacketLabel m) (hα : α.1 = Fin.last m)
      (a : ℝ), a < max 0 t.budget + 1 ∧
      ((t.sign = sign ∧ a ∈ C.tree.children sign t.band t.prefixValues ∧
          α = PacketLabel.child t.band t.prefixValues a) ∨
        ∃ j l : Fin m, a ∈ (C.backgroundAtlas l).tree.children sign j 0 ∧
          α = PacketLabel.child j 0 a) ∧
      U = (C.coefficient sign (α.terminalExponent hα)).domain}.Finite := by
  have hprim := dtlBudget_terminal_children_finite C C.tree t.sign t.band t.prefixValues
    (max 0 t.budget + 1)
  have hbg := dtlBudget_background_children_finite C (max 0 t.budget + 1)
  refine (hprim.union hbg).subset ?_
  intro U hU
  obtain ⟨sign, α, hα, a, ha, hcase, rfl⟩ := hU
  rcases hcase with ⟨hsign, hmem, rfl⟩ | ⟨j, l, hmem, rfl⟩
  · subst hsign
    exact Or.inl (Set.mem_biUnion ⟨hmem, ha⟩ (by
      rw [dite_eq_left hα]
      exact Set.mem_singleton _))
  · exact Or.inr (Set.mem_iUnion_of_mem sign (Set.mem_iUnion_of_mem j
      (Set.mem_iUnion_of_mem l (Set.mem_biUnion ⟨hmem, ha⟩ (by
        rw [dite_eq_left hα]
        exact Set.mem_singleton _)))))

/-- The window domains of a transition are kept at a larger budget. -/
private theorem dtlBudget_window_mono {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (s : TransitionRequest m) {B : ℝ} (hB : s.budget ≤ B)
    {U : Set (ComplexSpace n)}
    (hU : U ∈ PacketRequest.transitionWindowDomains C s) :
    U ∈ PacketRequest.transitionWindowDomains C { s with budget := B } := by
  unfold PacketRequest.transitionWindowDomains at hU ⊢
  rw [dite_eq_left (dtlBudget_window_finite C s)] at hU
  rw [dite_eq_left (dtlBudget_window_finite C { s with budget := B })]
  rw [Finset.mem_toList, Set.Finite.mem_toFinset] at hU ⊢
  obtain ⟨sign, α, hα, a, ha, hcase, rfl⟩ := hU
  rw [Set.mem_ofPred_eq]
  exact ⟨sign, α, hα, a, lt_of_lt_of_le ha (dtlBudget_cutoff_mono hB), hcase, rfl⟩

/-- The displayed transition lists are monotone in the budget of the base item of one
transition, its deepened copy included. -/
private theorem dtlBudget_baseTransition_mono {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (s : TransitionRequest m) {B : ℝ} (hB : s.budget ≤ B)
    {U : Set (ComplexSpace n)}
    (hU : U ∈ ItemDomainLists.baseTransition C ItemDomainLists.empty s) :
    U ∈ ItemDomainLists.baseTransition C ItemDomainLists.empty { s with budget := B } := by
  unfold ItemDomainLists.baseTransition at hU ⊢
  rcases List.mem_append.mp hU with hU | hU
  · rcases List.mem_append.mp hU with hU | hU
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
        (dtlBudget_window_mono C s hB hU))))
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
        (C.transitionDomains_budget s B U hB hU))))
  · simp [ItemDomainLists.empty] at hU

/-- The deepened budget `max 0 budget + depth` grows with the budget, the depth being unchanged. -/
private theorem dtlBudget_deepened_mono {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (γ : Space m) (t : TransitionRequest m) {B : ℝ}
    (hB : t.budget ≤ B) :
    (displayedDeepened C γ t).budget ≤ (displayedDeepened C γ { t with budget := B }).budget := by
  show max 0 t.budget + displayedTransitionDepth C γ t ≤
    max 0 B + displayedTransitionDepth C γ { t with budget := B }
  have hd : displayedTransitionDepth C γ { t with budget := B } = displayedTransitionDepth C γ t :=
    rfl
  have h0 : max 0 t.budget ≤ max 0 B := max_le (le_max_left _ _) (le_trans hB (le_max_right _ _))
  rw [hd]
  linarith

/-- The main uses of a transition are kept at a larger budget. -/
private theorem dtlBudget_mainUses_mono {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (t : TransitionRequest m) {B : ℝ} (hB : t.budget ≤ B) {u : PacketDomainUse m}
    (hu : u ∈ displayedTransitionMainUses F C γ scaleCoeff t) :
    u ∈ displayedTransitionMainUses F C γ scaleCoeff { t with budget := B } := by
  unfold displayedTransitionMainUses at hu ⊢
  have hL : ∀ v ∈ transitionUses F C γ scaleCoeff t ++ backgroundTransitionUses C γ t ++
      backgroundTransitionUses C γ (displayedDeepened C γ t),
      v ∈ transitionUses F C γ scaleCoeff { t with budget := B } ++
        backgroundTransitionUses C γ { t with budget := B } ++
        backgroundTransitionUses C γ (displayedDeepened C γ { t with budget := B }) := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · rcases List.mem_append.mp hv with hv | hv
      · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
          (dtlBudget_transitionUses_mono F C γ scaleCoeff t hB hv))))
      · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
          (backgroundTransitionUses_budget_mono C γ t hB hv))))
    · exact List.mem_append.mpr (Or.inr
        (backgroundTransitionUses_budget_mono C γ (displayedDeepened C γ t)
          (B := (displayedDeepened C γ { t with budget := B }).budget)
          (dtlBudget_deepened_mono C γ t hB) hv))
  exact hL u hu


/- Proof sketch. Write `t' := { t with budget := B }`. `displayedTransitionDepth C γ t` reads only the sign, band and
prefix of `t` (DisplayedItems.lean, `displayedTransitionDepth`), so `displayedDeepened C γ t'` is
`displayedDeepened C γ t` with the larger budget `max 0 B + d ≥ max 0 t.budget + d`. Each part of
`displayedTransitionLists` grows with the budget: the window domains (`PacketRequest.transitionWindowDomains`: the
children below `max 0 budget + 1`, a finite set by `PacketRequest.transitionWindowDomains_finite`, grows with the
budget), the base core's list (`C.transitionDomains_budget`), and the main uses: the truncation children of
`sourcePrefixTruncation` below the budget on the displayed tree and on the background trees grow with the budget, so
`transitionUses` and `backgroundTransitionUses` of `t` are among those of `t'`; then
`List.mem_flatMap` for `displayedMainUseDomains`.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,101–158. -/
open Hilbert16.CleanRoom.Series in
/-- Increasing the budget keeps the earlier domains of each generated window. -/
theorem displayedNativeTransitionBackgroundDomains_budget {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (γ : Space m) {t : TransitionRequest m} {B : ℝ}
    (le : t.budget ≤ B) {U : Set (ComplexSpace n)}
    (listed : U ∈ displayedNativeTransitionBackgroundDomains C γ t) :
    U ∈ displayedNativeTransitionBackgroundDomains C γ { t with budget := B } := by
  have deepLe : (displayedDeepened C γ t).budget ≤ (displayedDeepened C γ { t with budget := B }).budget := by
    change max 0 t.budget + displayedTransitionDepth C γ t ≤ max 0 B + displayedTransitionDepth C γ t
    exact add_le_add (max_le_max (le_refl (0 : ℝ)) le) le_rfl
  rcases List.mem_append.mp listed with source | factors
  · apply List.mem_append_left
    rcases List.mem_append.mp source with original | deepened
    · exact List.mem_append_left _ (backgroundChildDomains_budget (K := C) le original)
    · exact List.mem_append_right _ (backgroundChildDomains_budget (K := C) deepLe deepened)
  · obtain ⟨s, hs, domain⟩ := List.mem_flatMap.mp factors
    let budget := (displayedDeepened C γ { t with budget := B }).budget
    have transfer : { s with budget := budget } ∈ displayedFactorTransitions C γ
        { t with budget := B } ∧ s.budget ≤ budget := by
      unfold displayedFactorTransitions at hs ⊢
      rcases List.mem_cons.mp hs with rfl | factor
      · exact ⟨List.mem_cons_self, deepLe⟩
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp factor
        exact ⟨List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f, hf, rfl⟩), deepLe⟩
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨_, transfer.1, backgroundChildDomains_budget (K := C) transfer.2 domain⟩)

/-- A larger budget at the same sign, band and prefix lists every domain that the displayed core lists
for the smaller one.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,101–158. -/
theorem displayedTransitionLists_budget {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m) (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) :
    ∀ (t : TransitionRequest m) (B : ℝ) (U : Set (ComplexSpace n)), t.budget ≤ B →
      U ∈ displayedTransitionLists F C γ scaleCoeff scaleRep t →
      U ∈ displayedTransitionLists F C γ scaleCoeff scaleRep { t with budget := B } := by
  intro t B U hB hU
  unfold displayedTransitionLists at hU ⊢
  rcases List.mem_append.mp hU with transition | parent
  swap
  · exact List.mem_append_right _ parent
  apply List.mem_append_left
  rcases List.mem_append.mp transition with hU | hU
  · apply List.mem_append_left
    rcases List.mem_append.mp hU with hU | hU
    · rcases List.mem_append.mp hU with hU | hU
      · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
          (dtlBudget_baseTransition_mono C t hB hU))))
      · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
          (dtlBudget_baseTransition_mono C (displayedDeepened C γ t)
            (dtlBudget_deepened_mono C γ t hB) hU))))
    · obtain ⟨u, hu, hU⟩ := List.mem_flatMap.mp hU
      exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
        ⟨u, dtlBudget_mainUses_mono F C γ scaleCoeff t hB hu, hU⟩))
  · apply List.mem_append_right
    rcases List.mem_append.mp hU with hU | backgrounds
    swap
    · exact List.mem_append_right _ (displayedNativeTransitionBackgroundDomains_budget C γ hB backgrounds)
    apply List.mem_append_left
    rcases List.mem_append.mp hU with hU | hU
    · apply List.mem_append_left
      unfold displayedDeepBackgroundTerminalDomains at hU ⊢
      obtain ⟨u, hu, hU⟩ := List.mem_flatMap.mp hU
      exact List.mem_flatMap.mpr ⟨u,
        backgroundTransitionUses_budget_mono C γ (displayedDeepened C γ t)
          (B := (displayedDeepened C γ { t with budget := B }).budget)
          (dtlBudget_deepened_mono C γ t hB) hu, hU⟩
    · apply List.mem_append_right
      obtain ⟨u, hu, hU⟩ := List.mem_flatMap.mp hU
      let budget := (displayedDeepened C γ { t with budget := B }).budget
      have transfer : { u with budget := budget } ∈ displayedFactorTransitions C γ
          { t with budget := B } ∧ u.budget ≤ budget := by
        unfold displayedFactorTransitions at hu ⊢
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ⟨List.mem_cons_self, dtlBudget_deepened_mono C γ t hB⟩
        · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hu
          exact ⟨List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f, hf, rfl⟩),
            dtlBudget_deepened_mono C γ t hB⟩
      exact List.mem_flatMap.mpr ⟨_, transfer.1, dtlBudget_baseTransition_mono C u transfer.2 hU⟩

end Hilbert16.ExponentialMonomial
