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
import Hilbert16.IndependentDerivatives.DerivItemLists
import Hilbert16.IndependentDerivatives.Pending.BaseItemBudget
import Hilbert16.IndependentDerivatives.Pending.BaseItemNhds
import Hilbert16.Retest.FormalArray
/-!
# The source-closed lists are germ neighbourhoods, growing with the budget

Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Every set of the window list of a transition is the coefficient domain of a terminal label,
hence a neighbourhood of the germ point. -/
private theorem transitionWindowDomains_nhds (C : PacketCore Tag F n b)
    (t : TransitionRequest m) (U : Set (ComplexSpace n))
    (hU : U ∈ PacketRequest.transitionWindowDomains C t) : U ∈ 𝓝 (fun j => (b j : ℂ)) := by
  rw [PacketRequest.transitionWindowDomains] at hU
  split at hU
  · rename_i hfin
    rw [Finset.mem_toList, hfin.mem_toFinset] at hU
    obtain ⟨sign, α, hα, a, ha, hcase, rfl⟩ := hU
    exact IsOpen.mem_nhds (C.coefficient sign (α.terminalExponent hα)).domain_open
      (C.coefficient sign (α.terminalExponent hα)).contains_germ
  · simp at hU

/-- The terminal-domain list of a label pair holds at most its coefficient domain, which is a
neighbourhood of the germ point. -/
private theorem labelTerminalDomains_nhds (C : PacketCore Tag F n b) (x : Bool × PacketLabel m)
    (U : Set (ComplexSpace n)) (hU : U ∈ PacketRequest.labelTerminalDomains C x) :
    U ∈ 𝓝 (fun j => (b j : ℂ)) := by
  rw [PacketRequest.labelTerminalDomains] at hU
  split at hU
  · rename_i hx
    simp only [List.mem_singleton] at hU
    subst hU
    exact IsOpen.mem_nhds (C.coefficient x.1 (x.2.terminalExponent hx)).domain_open
      (C.coefficient x.1 (x.2.terminalExponent hx)).contains_germ
  · simp at hU

/- Proof sketch. Every list is an append and a `flatMap` of base lists (`List.mem_append`,
`List.mem_flatMap`, `dite`); each base list consists of germ neighbourhoods: the coefficient
domains of the terminal labels (`transitionWindowDomains_nhds`,
`labelTerminalDomains_nhds`), the base core's own lists (`C.transitionDomains_nhds`,
`C.labelDomains_nhds`, `C.useDomains_nhds`) and the listed ones (`X.transition_nhds`,
`X.label_nhds`, `X.use_nhds`). -/
/-- Every set of the source-closed lists is a neighbourhood of the germ point.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127. -/
theorem derivItemLists_nhds (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    (tree : PacketTree m n b) :
    (∀ (t : TransitionRequest m) (U : Set (ComplexSpace n)),
      U ∈ derivTransitionLists C X tree t → U ∈ 𝓝 (fun j => (b j : ℂ))) ∧
    (∀ (u : PacketDomainUse m) (U : Set (ComplexSpace n)),
      U ∈ derivUseLists C X u → U ∈ 𝓝 (fun j => (b j : ℂ))) := by
  have hBT : ∀ (t : TransitionRequest m) (U : Set (ComplexSpace n)),
      U ∈ X.baseTransition C t → U ∈ 𝓝 (fun j => (b j : ℂ)) := by
    intro t U h
    simp only [ItemDomainLists.baseTransition, List.mem_append] at h
    rcases h with (h | h) | h
    · exact transitionWindowDomains_nhds C t U h
    · exact C.transitionDomains_nhds t U h
    · exact X.transition_nhds t U h
  have hBL : ∀ (x : Bool × PacketLabel m) (U : Set (ComplexSpace n)),
      U ∈ X.baseLabel C x → U ∈ 𝓝 (fun j => (b j : ℂ)) := by
    intro x U h
    simp only [ItemDomainLists.baseLabel, List.mem_append] at h
    rcases h with (h | h) | h
    · exact labelTerminalDomains_nhds C x U h
    · exact C.labelDomains_nhds x U h
    · exact X.label_nhds x U h
  have hBU : ∀ (u : PacketDomainUse m) (U : Set (ComplexSpace n)),
      U ∈ X.baseUse C u → U ∈ 𝓝 (fun j => (b j : ℂ)) := by
    intro u U h
    simp only [ItemDomainLists.baseUse, List.mem_append] at h
    rcases h with (h | h) | h
    · exact labelTerminalDomains_nhds C (u.sign, u.label) U h
    · exact C.useDomains_nhds u U h
    · exact X.use_nhds u U h
  have hUse : ∀ (u : PacketDomainUse m) (U : Set (ComplexSpace n)),
      U ∈ derivUseLists C X u → U ∈ 𝓝 (fun j => (b j : ℂ)) := by
    intro u U h
    simp only [derivUseLists, List.mem_append] at h
    rcases h with (h | h) | h
    · exact hBU u U h
    · exact hBL (u.sign, u.label) U h
    · split at h
      · exact hBU (derivOwnBandUse u ‹_›) U h
      · simp at h
  constructor
  · intro t U h
    simp only [derivTransitionLists, List.mem_append] at h
    rcases h with h | h
    · exact hBT t U h
    · obtain ⟨u, -, hu⟩ := List.mem_flatMap.mp h
      exact hUse u U hu
  · exact hUse

/-- Every set of the lists of a label pair is a neighbourhood of the germ point.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127. -/
theorem derivLabelLists_nhds (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    (x : Bool × PacketLabel m) (U : Set (ComplexSpace n)) (hU : U ∈ derivLabelLists C X x) :
    U ∈ 𝓝 (fun j => (b j : ℂ)) := by
  rw [derivLabelLists, List.mem_append] at hU
  rcases hU with h | h
  · exact (ItemDomainLists.base_nhds C X).2.1 x U h
  · split at h
    · exact (ItemDomainLists.base_nhds C X).2.2 _ U h
    · exact (List.not_mem_nil h).elim

/-- The coefficient domain of a label on the last band; empty on any other label. -/
private def derivWindowCoeff (C : PacketCore Tag F n b) (sign : Bool) (α : PacketLabel m) :
    Set (ComplexSpace n) :=
  if h : α.1 = Fin.last m then (C.coefficient sign (α.terminalExponent h)).domain else ∅

/-- The children of a tree at a prefix that lie below a bound form a finite set. -/
private theorem derivWindow_children_finite (T : PacketTree m n b) (sign : Bool) (j : Fin m)
    (β : Space j.val) (M : ℝ) : {a : ℝ | a ∈ T.children sign j β ∧ a < M}.Finite :=
  (T.children_left_finite sign j β M).subset fun _ h => ⟨h.1, Set.mem_Iic.mpr (le_of_lt h.2)⟩

/-- The terminal coefficient domains of the window of a transition form a finite set: the window
is covered by the coefficient domains of the finitely many children below the budget.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,101–158. -/
private theorem derivWindow_finite (C : PacketCore Tag F n b) (t : TransitionRequest m) :
    {U : Set (ComplexSpace n) | ∃ (sign : Bool) (α : PacketLabel m) (hα : α.1 = Fin.last m)
      (a : ℝ), a < max 0 t.budget + 1 ∧
      ((t.sign = sign ∧ a ∈ C.tree.children sign t.band t.prefixValues ∧
          α = PacketLabel.child t.band t.prefixValues a) ∨
        ∃ j l : Fin m, a ∈ (C.backgroundAtlas l).tree.children sign j 0 ∧
          α = PacketLabel.child j 0 a) ∧
      U = (C.coefficient sign (α.terminalExponent hα)).domain}.Finite := by
  apply (Set.finite_iUnion fun sign : Bool =>
    ((derivWindow_children_finite C.tree sign t.band t.prefixValues (max 0 t.budget + 1)).image
        (fun a => derivWindowCoeff C sign (PacketLabel.child t.band t.prefixValues a))).union
      (Set.finite_iUnion fun j : Fin m => Set.finite_iUnion fun l : Fin m =>
        ((derivWindow_children_finite (C.backgroundAtlas l).tree sign j 0
            (max 0 t.budget + 1)).image
          (fun a => derivWindowCoeff C sign (PacketLabel.child j 0 a))))).subset
  rintro U ⟨sign, α, hα, a, hlt, hdisj, rfl⟩
  refine Set.mem_iUnion_of_mem sign ?_
  rcases hdisj with ⟨-, ha, rfl⟩ | ⟨j, l, ha, rfl⟩
  · have hval : (C.coefficient sign ((PacketLabel.child t.band t.prefixValues a).terminalExponent
        hα)).domain = derivWindowCoeff C sign (PacketLabel.child t.band t.prefixValues a) := by
      unfold derivWindowCoeff
      rw [dif_pos hα]
    rw [hval]
    exact Set.mem_union_left _ ⟨a, ⟨ha, hlt⟩, rfl⟩
  · have hval : (C.coefficient sign ((PacketLabel.child j 0 a).terminalExponent hα)).domain
        = derivWindowCoeff C sign (PacketLabel.child j 0 a) := by
      unfold derivWindowCoeff
      rw [dif_pos hα]
    rw [hval]
    exact Set.mem_union_right _
      (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨l, ⟨a, ⟨ha, hlt⟩, rfl⟩⟩⟩)

/-- The window of a transition is the list of its finite coefficient-domain set. -/
private theorem derivWindow_eq_toList (C : PacketCore Tag F n b) (t : TransitionRequest m) :
    PacketRequest.transitionWindowDomains C t = (derivWindow_finite C t).toFinset.toList := by
  unfold PacketRequest.transitionWindowDomains
  rw [dif_pos (derivWindow_finite C t)]

/-- The window list of a transition grows with its budget.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,101–158. -/
private theorem derivWindow_budget (C : PacketCore Tag F n b) (t : TransitionRequest m) (B : ℝ)
    (U : Set (ComplexSpace n)) (hB : t.budget ≤ B) :
    U ∈ PacketRequest.transitionWindowDomains C t →
      U ∈ PacketRequest.transitionWindowDomains C { t with budget := B } := by
  intro hU
  rw [derivWindow_eq_toList C t, Finset.mem_toList, Set.Finite.mem_toFinset,
    Set.mem_setOf_eq] at hU
  rw [derivWindow_eq_toList C { t with budget := B }, Finset.mem_toList,
    Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  obtain ⟨sign, α, hα, a, hlt, hdisj, hUeq⟩ := hU
  have hm := max_le_max (le_refl (0 : ℝ)) hB
  refine ⟨sign, α, hα, a, ?_, hdisj, hUeq⟩
  linarith

/-- The base list of a transition at a budget is contained in its base list at every larger budget.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127. -/
private theorem derivBase_budget (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    (t : TransitionRequest m) (B : ℝ) (U : Set (ComplexSpace n)) (hB : t.budget ≤ B) :
    U ∈ X.baseTransition C t → U ∈ X.baseTransition C { t with budget := B } := by
  intro hU
  unfold ItemDomainLists.baseTransition at hU ⊢
  rcases List.mem_append.mp hU with h | h
  · rcases List.mem_append.mp h with h₁ | h₂
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr
        (Or.inl (derivWindow_budget C t B U hB h₁))))
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr
        (Or.inr (C.transitionDomains_budget t B U hB h₂))))
  · exact List.mem_append.mpr (Or.inr (X.transition_budget t B U hB h))

private theorem sourcePrefixTruncation_terms_mono {m n : ℕ} {b : Space n}
    (T : PacketTree m n b) (sign : Bool) (j : Fin m) (α : Space j.val)
    (M N : ℝ) (hMN : M ≤ N) {a : ℝ}
    (ha : a ∈ (sourcePrefixTruncation T sign j α M).terms) :
    a ∈ (sourcePrefixTruncation T sign j α N).terms := by
  apply ((sourcePrefixTruncation T sign j α N).exact_terms a).mpr
  have ha' := ((sourcePrefixTruncation T sign j α M).exact_terms a).mp ha
  have hcut : (sourcePrefixTruncation T sign j α M).cutoff ≤
      (sourcePrefixTruncation T sign j α N).cutoff := by
    change max 0 M + 1 ≤ max 0 N + 1
    exact add_le_add (max_le_max (le_refl (0 : ℝ)) hMN) (le_refl (1 : ℝ))
  exact ⟨ha'.1, lt_of_lt_of_le ha'.2 hcut⟩

/- Proof sketch. `derivTransitionLists C X tree t = X.baseTransition C t ++ (derivSourceUses C tree t).flatMap …`.
First summand: `ItemDomainLists.baseTransition_budget C X` (Pending/BaseItemBudget.lean). Second: the parent use does not
depend on the budget; a child use or background child use of `t` is one of `{t with budget := B}`, because the terms of
`sourcePrefixTruncation T sign j α M` are the children below `max 0 M + 1` (`exact_terms`), and
`max 0 t.budget + 1 ≤ max 0 B + 1` when `t.budget ≤ B`; the lists of a use do not depend on the transition. -/
/-- The lists of a transition grow with its budget.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–77,101–127. -/
theorem derivTransitionLists_budget (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    (tree : PacketTree m n b) :
    ∀ (t : TransitionRequest m) (B : ℝ) (U : Set (ComplexSpace n)), t.budget ≤ B →
      U ∈ derivTransitionLists C X tree t → U ∈ derivTransitionLists C X tree { t with budget := B } := by
  intro t B U hB hU
  have hUses (u : PacketDomainUse m) (hu : u ∈ derivSourceUses C tree t) :
      u ∈ derivSourceUses C tree { t with budget := B } := by
    unfold derivSourceUses at hu ⊢
    rcases List.mem_cons.mp hu with hparent | hu
    · exact List.mem_cons.mpr (Or.inl hparent)
    · rcases List.mem_append.mp hu with hmain | hbackground
      · apply List.mem_cons.mpr
        right
        apply List.mem_append.mpr
        left
        rcases List.mem_map.mp hmain with ⟨a, ha, rfl⟩
        apply List.mem_map.mpr
        refine ⟨a, ?_, rfl⟩
        simpa using sourcePrefixTruncation_terms_mono tree t.sign t.band t.prefixValues
          t.budget B hB (Finset.mem_toList.mp ha)
      · apply List.mem_cons.mpr
        right
        apply List.mem_append.mpr
        right
        rcases List.mem_flatMap.mp hbackground with ⟨l, hl, hsigns⟩
        rcases List.mem_flatMap.mp hsigns with ⟨sign, hsign, hjs⟩
        rcases List.mem_flatMap.mp hjs with ⟨j, hj, hterms⟩
        rcases List.mem_map.mp hterms with ⟨a, ha, rfl⟩
        apply List.mem_flatMap.mpr
        refine ⟨l, hl, ?_⟩
        apply List.mem_flatMap.mpr
        refine ⟨sign, hsign, ?_⟩
        apply List.mem_flatMap.mpr
        refine ⟨j, hj, ?_⟩
        apply List.mem_map.mpr
        refine ⟨a, ?_, rfl⟩
        simpa using sourcePrefixTruncation_terms_mono (C.backgroundAtlas l).tree sign j 0
          t.budget B hB (Finset.mem_toList.mp ha)
  unfold derivTransitionLists at hU ⊢
  rcases List.mem_append.mp hU with hbase | hsource
  · apply List.mem_append.mpr
    left
    exact derivBase_budget C X t B U hB hbase
  · apply List.mem_append.mpr
    right
    rcases List.mem_flatMap.mp hsource with ⟨u, hu, hmem⟩
    apply List.mem_flatMap.mpr
    exact ⟨u, hUses u hu, hmem⟩

end Hilbert16.IndependentDerivatives
