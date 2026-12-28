import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.TransitionWindowDomainsFinite
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.JointFrameLists
import Hilbert16.Retest.FormalArray
/-! # Neighbourhood and budget facts of the joint frame lists -/

noncomputable section

namespace Hilbert16.RawPackets

open Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The terminal coefficient domains (of the coefficient family `M`) of the children of one node
of a tree strictly below a bound form a finite set. -/
private theorem jfl_childDomains_finite (M : PacketCore Tag F n b) (T : PacketTree m n b)
    (sign : Bool) (j : Fin m) (α : Space j.val) (X : ℝ) :
    (⋃ a ∈ T.children sign j α ∩ Set.Iic X,
      if h : (PacketLabel.child j α a).1 = Fin.last m then
        {(M.coefficient sign ((PacketLabel.child j α a).terminalExponent h)).domain}
      else
        ∅).Finite :=
  (T.children_left_finite sign j α X).biUnion fun a _ => by
    by_cases h : (PacketLabel.child j α a).1 = Fin.last m
    · rw [dite_eq_left h]
      exact Set.finite_singleton _
    · rw [dite_eq_right h]
      exact Set.finite_empty

/-- The zero-prefix children of every background tree, below a bound, give finitely many terminal
coefficient domains of the coefficient family `M`. -/
private theorem jfl_backgroundDomains_finite (M C : PacketCore Tag F n b) (X : ℝ) :
    (⋃ (sign : Bool) (j : Fin m) (l : Fin m),
      ⋃ a ∈ (C.backgroundAtlas l).tree.children sign j 0 ∩ Set.Iic X,
        if h : (PacketLabel.child j 0 a).1 = Fin.last m then
          {(M.coefficient sign ((PacketLabel.child j 0 a).terminalExponent h)).domain}
        else
          ∅).Finite := by
  refine Set.finite_iUnion fun sign => ?_
  refine Set.finite_iUnion fun j => ?_
  refine Set.finite_iUnion fun l => ?_
  exact jfl_childDomains_finite M (C.backgroundAtlas l).tree sign j 0 X

/-- The window of a transition, with the coefficients of the core `M` and the trees of `C`, has a
finite set of domains. -/
private theorem jfl_window_finite (C M : PacketCore Tag F n b) (t : TransitionRequest m) :
    {U : Set (ComplexSpace n) | ∃ (sign : Bool) (α : PacketLabel m) (hα : α.1 = Fin.last m)
      (a : ℝ), a < max 0 t.budget + 1 ∧
      ((t.sign = sign ∧ a ∈ C.tree.children sign t.band t.prefixValues ∧
          α = PacketLabel.child t.band t.prefixValues a) ∨
        ∃ j l : Fin m, a ∈ (C.backgroundAtlas l).tree.children sign j 0 ∧
          α = PacketLabel.child j 0 a) ∧
      U = (M.coefficient sign (α.terminalExponent hα)).domain}.Finite := by
  have hprim := jfl_childDomains_finite M C.tree t.sign t.band t.prefixValues
    (max 0 t.budget + 1)
  have hbg := jfl_backgroundDomains_finite M C (max 0 t.budget + 1)
  refine (hprim.union hbg).subset ?_
  intro U hU
  obtain ⟨sign, α, hα, a, ha, hcase, rfl⟩ := hU
  rcases hcase with ⟨hsign, hmem, rfl⟩ | ⟨j, l, hmem, rfl⟩
  · subst hsign
    exact Or.inl (Set.mem_biUnion ⟨hmem, ha.le⟩ (by
      rw [dite_eq_left hα]
      exact Set.mem_singleton _))
  · exact Or.inr (Set.mem_iUnion_of_mem sign (Set.mem_iUnion_of_mem j
      (Set.mem_iUnion_of_mem l (Set.mem_biUnion ⟨hmem, ha.le⟩ (by
        rw [dite_eq_left hα]
        exact Set.mem_singleton _)))))

/-- The terminal coefficient domains of the window on a core, as a neighbourhood list. -/
private theorem jfl_pktWindow_nhds (D : PacketCore Tag F n b) (t : TransitionRequest m)
    (U : Set (ComplexSpace n)) (hU : U ∈ PacketRequest.transitionWindowDomains D t) :
    U ∈ 𝓝 (fun j => (b j : ℂ)) := by
  classical
  unfold PacketRequest.transitionWindowDomains at hU
  split at hU
  · rename_i hfinite
    have hmem : U ∈ hfinite.toFinset := Finset.mem_toList.mp hU
    rw [Set.Finite.mem_toFinset] at hmem
    obtain ⟨sign, α, hα, a, _, _, rfl⟩ := hmem
    exact (D.coefficient sign (α.terminalExponent hα)).domain_open.mem_nhds
      (D.coefficient sign (α.terminalExponent hα)).contains_germ
  · simp at hU

/-- The window domains of a transition on the context tree with the coefficients of a member. -/
private theorem jfl_jointWindow_nhds (C M : PacketCore Tag F n b) (t : TransitionRequest m)
    (U : Set (ComplexSpace n)) (hU : U ∈ transitionWindowDomainsIn C M t) :
    U ∈ 𝓝 (fun j => (b j : ℂ)) := by
  unfold transitionWindowDomainsIn at hU
  split at hU
  · rename_i hfinite
    have hmem : U ∈ hfinite.toFinset := Finset.mem_toList.mp hU
    rw [Set.Finite.mem_toFinset] at hmem
    obtain ⟨sign, α, hα, a, _, _, rfl⟩ := hmem
    exact (M.coefficient sign (α.terminalExponent hα)).domain_open.mem_nhds
      (M.coefficient sign (α.terminalExponent hα)).contains_germ
  · simp at hU

/-- The coefficient domain of a label pair when it is a label of the last band. -/
private theorem jfl_labelTerminal_nhds (D : PacketCore Tag F n b) (x : Bool × PacketLabel m)
    (U : Set (ComplexSpace n)) (hU : U ∈ PacketRequest.labelTerminalDomains D x) :
    U ∈ 𝓝 (fun j => (b j : ℂ)) := by
  by_cases h : x.2.1 = Fin.last m
  · rw [PacketRequest.labelTerminalDomains, dite_eq_left h, List.mem_singleton] at hU
    subst hU
    exact (D.coefficient x.1 (x.2.terminalExponent h)).domain_open.mem_nhds
      (D.coefficient x.1 (x.2.terminalExponent h)).contains_germ
  · rw [PacketRequest.labelTerminalDomains, dite_eq_right h] at hU
    simp at hU

/-- The base transition list of the empty item lists consists of neighbourhoods of the germ. -/
private theorem jfl_baseTransition_nhds (D : PacketCore Tag F n b) (t : TransitionRequest m)
    (U : Set (ComplexSpace n))
    (hU : U ∈ ItemDomainLists.baseTransition D ItemDomainLists.empty t) :
    U ∈ 𝓝 (fun j => (b j : ℂ)) := by
  unfold ItemDomainLists.baseTransition at hU
  rcases List.mem_append.mp hU with hU | hU
  · rcases List.mem_append.mp hU with hU | hU
    · exact jfl_pktWindow_nhds D t U hU
    · exact D.transitionDomains_nhds t U hU
  · simp [ItemDomainLists.empty] at hU

/-- The base label list of the empty item lists consists of neighbourhoods of the germ. -/
private theorem jfl_baseLabel_nhds (D : PacketCore Tag F n b) (x : Bool × PacketLabel m)
    (U : Set (ComplexSpace n))
    (hU : U ∈ ItemDomainLists.baseLabel D ItemDomainLists.empty x) :
    U ∈ 𝓝 (fun j => (b j : ℂ)) := by
  unfold ItemDomainLists.baseLabel at hU
  rcases List.mem_append.mp hU with hU | hU
  · rcases List.mem_append.mp hU with hU | hU
    · exact jfl_labelTerminal_nhds D x U hU
    · exact D.labelDomains_nhds x U hU
  · simp [ItemDomainLists.empty] at hU

/-- The base use list of the empty item lists consists of neighbourhoods of the germ. -/
private theorem jfl_baseUse_nhds (D : PacketCore Tag F n b) (u : PacketDomainUse m)
    (U : Set (ComplexSpace n))
    (hU : U ∈ ItemDomainLists.baseUse D ItemDomainLists.empty u) :
    U ∈ 𝓝 (fun j => (b j : ℂ)) := by
  unfold ItemDomainLists.baseUse at hU
  rcases List.mem_append.mp hU with hU | hU
  · rcases List.mem_append.mp hU with hU | hU
    · exact jfl_labelTerminal_nhds D (u.sign, u.label) U hU
    · exact D.useDomains_nhds u U hU
  · simp [ItemDomainLists.empty] at hU

/-- The window domains of a transition on a core grow with the budget. -/
private theorem jfl_pktWindow_budget_mono (D : PacketCore Tag F n b) (t : TransitionRequest m)
    (B : ℝ) (hB : t.budget ≤ B) (U : Set (ComplexSpace n))
    (hU : U ∈ PacketRequest.transitionWindowDomains D t) :
    U ∈ PacketRequest.transitionWindowDomains D { t with budget := B } := by
  have hfin := PacketRequest.transitionWindowDomains_finite D { t with budget := B }
  have hfin' := PacketRequest.transitionWindowDomains_finite D t
  unfold PacketRequest.transitionWindowDomains at hU ⊢
  rw [dite_eq_left hfin]
  rw [dite_eq_left hfin'] at hU
  rw [Finset.mem_toList, Set.Finite.mem_toFinset] at hU ⊢
  obtain ⟨sign, α, hα, a, ha, hcond, rfl⟩ := hU
  refine ⟨sign, α, hα, a, ?_, hcond, rfl⟩
  show a < max 0 B + 1
  exact lt_of_lt_of_le ha (by linarith [max_le_max (le_refl (0 : ℝ)) hB])

/-- The joint window domains of a transition grow with the budget. -/
private theorem jfl_jointWindow_budget_mono (C M : PacketCore Tag F n b) (t : TransitionRequest m)
    (B : ℝ) (hB : t.budget ≤ B) (U : Set (ComplexSpace n))
    (hU : U ∈ transitionWindowDomainsIn C M t) :
    U ∈ transitionWindowDomainsIn C M { t with budget := B } := by
  have hfin := jfl_window_finite C M { t with budget := B }
  have hfin' := jfl_window_finite C M t
  unfold transitionWindowDomainsIn at hU ⊢
  rw [dite_eq_left hfin]
  rw [dite_eq_left hfin'] at hU
  rw [Finset.mem_toList, Set.Finite.mem_toFinset] at hU ⊢
  obtain ⟨sign, α, hα, a, ha, hcond, rfl⟩ := hU
  refine ⟨sign, α, hα, a, ?_, hcond, rfl⟩
  show a < max 0 B + 1
  exact lt_of_lt_of_le ha (by linarith [max_le_max (le_refl (0 : ℝ)) hB])

/-- The base transition list of the empty item lists grows with the budget. -/
private theorem jfl_baseTransition_budget_mono (D : PacketCore Tag F n b) (t : TransitionRequest m)
    (B : ℝ) (hB : t.budget ≤ B) (U : Set (ComplexSpace n))
    (hU : U ∈ ItemDomainLists.baseTransition D ItemDomainLists.empty t) :
    U ∈ ItemDomainLists.baseTransition D ItemDomainLists.empty { t with budget := B } := by
  unfold ItemDomainLists.baseTransition at hU ⊢
  rcases List.mem_append.mp hU with hU | hU
  · rcases List.mem_append.mp hU with hW | hD
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr
        (Or.inl (jfl_pktWindow_budget_mono D t B hB U hW))))
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr
        (Or.inr (D.transitionDomains_budget t B U hB hD))))
  · simp [ItemDomainLists.empty] at hU

/-- The joint frame lists are neighbourhoods of the germ point, and the list of a transition grows
with its budget. Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77. -/
theorem jointFrameLists_facts {β : Type} [Fintype β] (C : PacketCore Tag F n b)
    (M : β → PacketCore Tag F n b) :
    (∀ (t : TransitionRequest m) (U : Set (ComplexSpace n)),
      U ∈ jointTransitionDomains C M t → U ∈ 𝓝 (fun j => (b j : ℂ))) ∧
    (∀ (x : Bool × PacketLabel m) (U : Set (ComplexSpace n)),
      U ∈ jointLabelDomains C M x → U ∈ 𝓝 (fun j => (b j : ℂ))) ∧
    (∀ (u : PacketDomainUse m) (U : Set (ComplexSpace n)),
      U ∈ jointUseDomains C M u → U ∈ 𝓝 (fun j => (b j : ℂ))) ∧
    ∀ (t : TransitionRequest m) (B : ℝ) (U : Set (ComplexSpace n)), t.budget ≤ B →
      U ∈ jointTransitionDomains C M t → U ∈ jointTransitionDomains C M { t with budget := B } := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t U hU
    unfold jointTransitionDomains at hU
    rcases List.mem_append.mp hU with hU | hU
    · exact C.transitionDomains_nhds t U hU
    · obtain ⟨i, _, hU⟩ := List.mem_flatMap.mp hU
      rcases List.mem_append.mp hU with hU | hU
      · exact jfl_jointWindow_nhds C (M i) t U hU
      · exact jfl_baseTransition_nhds (M i) t U hU
  · intro x U hU
    unfold jointLabelDomains at hU
    rcases List.mem_append.mp hU with hU | hU
    · exact C.labelDomains_nhds x U hU
    · obtain ⟨i, _, hU⟩ := List.mem_flatMap.mp hU
      exact jfl_baseLabel_nhds (M i) x U hU
  · intro u U hU
    unfold jointUseDomains at hU
    rcases List.mem_append.mp hU with hU | hU
    · exact C.useDomains_nhds u U hU
    · obtain ⟨i, _, hU⟩ := List.mem_flatMap.mp hU
      exact jfl_baseUse_nhds (M i) u U hU
  · intro t B U hB hU
    unfold jointTransitionDomains at hU ⊢
    rcases List.mem_append.mp hU with hU | hU
    · exact List.mem_append.mpr (Or.inl (C.transitionDomains_budget t B U hB hU))
    · obtain ⟨i, hi, hU⟩ := List.mem_flatMap.mp hU
      refine List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨i, hi, ?_⟩))
      rcases List.mem_append.mp hU with hU | hU
      · exact List.mem_append.mpr (Or.inl (jfl_jointWindow_budget_mono C (M i) t B hB U hU))
      · exact List.mem_append.mpr (Or.inr (jfl_baseTransition_budget_mono (M i) t B hB U hU))

end Hilbert16.RawPackets
