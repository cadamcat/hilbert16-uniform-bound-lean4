import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanItems
noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint Set
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem mem_sourcePlanBackgroundUses (C : PacketCore Tag F n b)
    (R : PacketRequest m n k b) (y : PacketDomainUse m) :
    (y ∈ (List.finRange m).flatMap fun l => [true, false].flatMap fun sign =>
        (List.finRange m).flatMap fun j => R.transitions.flatMap fun t =>
          sourceMatchingBackgroundUsesAt C t l sign j) ↔
      ∃ t ∈ R.transitions, y ∈ sourceBackgroundUses C t := by
  simp only [sourceBackgroundUses, List.mem_flatMap]
  constructor
  · rintro ⟨l, hl, sign, hsign, j, hj, t, ht, hy⟩
    exact ⟨t, ht, l, hl, sign, hsign, j, hj, hy⟩
  · rintro ⟨t, ht, l, hl, sign, hsign, j, hj, hy⟩
    exact ⟨l, hl, sign, hsign, j, hj, t, ht, hy⟩

private theorem mem_initialSourceBaseUses (C : PacketCore Tag F n b) (R : PacketRequest m n k b)
    (v : PacketDomainUse m) :
    v ∈ ((((R.domainUses ++ fixedZeroUses C) ++ R.transitions.flatMap (sourceMainUses C)) ++
        (List.finRange m).flatMap (fun l => [true, false].flatMap fun sign =>
          (List.finRange m).flatMap fun j => R.transitions.flatMap fun t =>
            sourceMatchingBackgroundUsesAt C t l sign j)) ++ R.mainBandUses) ↔
      ((v ∈ R.domainUses ∨ v ∈ R.mainBandUses) ∨ v ∈ fixedZeroUses C ∨
        ∃ t ∈ R.transitions, v ∈ sourceMainUses C t ∨ v ∈ sourceBackgroundUses C t) := by
  rw [List.mem_append, List.mem_append, List.mem_append, List.mem_append,
    List.mem_flatMap, mem_sourcePlanBackgroundUses]
  constructor
  · rintro ((((asked | zero) | ⟨t, ht, main⟩) | ⟨t, ht, bg⟩) | band)
    · exact Or.inl (Or.inl asked)
    · exact Or.inr (Or.inl zero)
    · exact Or.inr (Or.inr ⟨t, ht, Or.inl main⟩)
    · exact Or.inr (Or.inr ⟨t, ht, Or.inr bg⟩)
    · exact Or.inl (Or.inr band)
  · rintro ((asked | band) | zero | ⟨t, ht, main | bg⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl asked)))
    · exact Or.inr band
    · exact Or.inl (Or.inl (Or.inl (Or.inr zero)))
    · exact Or.inl (Or.inl (Or.inr ⟨t, ht, main⟩))
    · exact Or.inl (Or.inr ⟨t, ht, bg⟩)

/-- Each use is an original use, a zero-prefix or listed band use,
or a use of a transition at its own band.
Source: 03-separation.tex:62–76,91–112; 04-calculus.tex:101–158. -/
theorem mem_buildInitialSourcePlan_domainUses (C : PacketCore Tag F n b)
    (R : PacketRequest m n k b) (u : PacketDomainUse m) :
    u ∈ (buildInitialSourcePlan C R).working.domainUses ↔
      ((u ∈ R.domainUses ∨ u ∈ R.mainBandUses) ∨ u ∈ fixedZeroUses C ∨
        ∃ t ∈ R.transitions, u ∈ sourceMainUses C t ∨ u ∈ sourceBackgroundUses C t) := by
  classical
  rw [buildInitialSourcePlan_domainUses, List.mem_append, List.mem_filter, decide_eq_true_eq]
  let gen := ((fixedZeroUses C ++ R.transitions.flatMap (sourceMainUses C)) ++
    (List.finRange m).flatMap (fun l => [true, false].flatMap fun sign =>
      (List.finRange m).flatMap fun j => R.transitions.flatMap fun t =>
        sourceMatchingBackgroundUsesAt C t l sign j)) ++ R.mainBandUses
  have membership : (u ∈ R.domainUses ∨ u ∈ gen) ↔
      ((u ∈ R.domainUses ∨ u ∈ R.mainBandUses) ∨ u ∈ fixedZeroUses C ∨
        ∃ t ∈ R.transitions, u ∈ sourceMainUses C t ∨ u ∈ sourceBackgroundUses C t) := by
    rw [← mem_initialSourceBaseUses]
    simp only [gen, List.mem_append]
    tauto
  rw [← membership]
  constructor
  · exact fun h => h.imp_right And.left
  · rintro (asked | added)
    · exact Or.inl asked
    · by_cases old : u ∈ R.domainUses
      · exact Or.inl old
      · exact Or.inr ⟨added, old⟩

/-- Each terminal use comes from the requested list, the fixed terminal
background zeros, or a child on its transition's fringe. Source: 03-separation.tex:91–112;
04-calculus.tex:101–158,280–304. -/
theorem terminalSourceUse_cases (C : PacketCore Tag F n b) (R : PacketRequest m n k b)
    {u : PacketDomainUse m} (used : u ∈ (buildInitialSourcePlan C R).working.domainUses)
    (terminal : u.label.1 = Fin.last m) :
    u ∈ R.domainUses ∨ u ∈ fixedZeroTerminalBackgroundUses C ∨
    (∃ t ∈ R.transitions, ∃ a ∈
      (sourcePrefixTruncation C.tree t.sign t.band t.prefixValues t.budget).terms,
      u = ⟨t.sign, PacketLabel.child t.band t.prefixValues a, none, t.band, .fringe⟩) ∨
    ∃ t ∈ R.transitions, ∃ (l : Fin m) (sign : Bool) (j : Fin m), t.Matches sign j 0 ∧
      ∃ a ∈ (sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).terms,
        u = ⟨sign, PacketLabel.child j 0 a, some l, j, .fringe⟩ := by
  classical
  have terminalDepth : u.label.1.val = m := congrArg Fin.val terminal
  rcases (mem_buildInitialSourcePlan_domainUses C R u).mp used with
      (asked | listed) | zero | ⟨t, transition, main | bg⟩
  · exact Or.inl asked
  · exact (Nat.not_lt_of_ge terminalDepth.ge (PacketRequest.mem_mainBandUses listed).1).elim
  · rcases (mem_fixedZeroUses C u).mp zero with main | ⟨l, j, sign, rfl⟩ | ⟨l, sign, rfl⟩
    · simp only [fixedZeroMainUses, List.mem_flatMap, List.mem_map] at main
      obtain ⟨_, _, j, _, rfl⟩ := main
      exact ((Fin.castSucc_lt_last j).ne terminal).elim
    · exact ((Fin.castSucc_lt_last j).ne terminal).elim
    · exact Or.inr (Or.inl (List.mem_flatMap.mpr
        ⟨l, List.mem_finRange l, List.mem_map.mpr ⟨sign, by cases sign <;> simp, rfl⟩⟩))
  · rcases List.mem_cons.mp main with rfl | child
    · exact ((Fin.castSucc_lt_last t.band).ne terminal).elim
    · obtain ⟨x, mem, same⟩ := List.mem_map.mp child
      exact Or.inr (Or.inr (Or.inl ⟨t, transition, x, Finset.mem_toList.mp mem, same.symm⟩))
  · simp only [sourceBackgroundUses, List.mem_flatMap] at bg
    obtain ⟨l, _, sign, _, j, _, child⟩ := bg
    unfold sourceMatchingBackgroundUsesAt at child
    split_ifs at child with matchAt
    · obtain ⟨x, mem, same⟩ := List.mem_map.mp child
      exact Or.inr (Or.inr (Or.inr ⟨t, transition, l, sign, j, matchAt, x, Finset.mem_toList.mp mem, same.symm⟩))
    · exact (List.not_mem_nil child).elim

#print axioms terminalSourceUse_cases

/-- Every source plan of the core lists the fixed terminal background zeros.
Source: 04-calculus.tex:141–158,315–354. -/
theorem fixedZeroTerminalUse_planned (C : PacketCore Tag F n b) {u : PacketDomainUse m}
    (fixed : u ∈ fixedZeroTerminalBackgroundUses C) (R : PacketRequest m n k b) :
    u ∈ (buildInitialSourcePlan C R).working.domainUses :=
  buildInitialSourcePlan_fixedZeroUse C R (List.mem_append_right _ fixed)

/-- Each new terminal use is a fixed use of every source plan, or belongs to a
source cut at the budget of its transition.
Source: 03-separation.tex:91–112,132–147 and 04-calculus.tex:141–158. -/
theorem terminalSourceUse_window_of_new (C : PacketCore Tag F n b) (R : PacketRequest m n k b)
    {u : PacketDomainUse m} (used : u ∈ (buildInitialSourcePlan C R).working.domainUses)
    (fresh : u ∉ R.domainUses) (terminal : u.label.1 = Fin.last m) :
    (∀ L, u ∈ (buildInitialSourcePlan C L).working.domainUses) ∨
    ∃ t ∈ R.transitions, ∃ a : ℝ, a < max 0 t.budget + 1 ∧
      ((t.sign = u.sign ∧ a ∈ C.tree.children u.sign t.band t.prefixValues ∧
          u.label = PacketLabel.child t.band t.prefixValues a) ∨
        ∃ j l : Fin m, a ∈ (C.backgroundAtlas l).tree.children u.sign j 0 ∧
          u.label = PacketLabel.child j 0 a) := by
  rcases terminalSourceUse_cases C R used terminal with original | fixed | ⟨t, ht, a, cut, rfl⟩ |
      ⟨t, ht, l, sign, j, _, a, cut, rfl⟩
  · exact (fresh original).elim
  · exact Or.inl (fixedZeroTerminalUse_planned C fixed)
  · obtain ⟨child, bound⟩ :=
      ((sourcePrefixTruncation C.tree t.sign t.band t.prefixValues t.budget).exact_terms a).mp cut
    exact Or.inr ⟨t, ht, a, bound, Or.inl ⟨rfl, child, rfl⟩⟩
  · obtain ⟨child, bound⟩ :=
      ((sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).exact_terms a).mp cut
    exact Or.inr ⟨t, ht, a, bound, Or.inr ⟨j, l, child, rfl⟩⟩

/-- A new terminal demand in a source plan comes from the source request
or from its finite cut. Source: 03-separation.tex:91–112,132–147;
04-calculus.tex:141–158. -/
theorem newTerminalLabel_of_sourcePlan {Tag : Type} (C : PacketCore Tag F n b)
    (R₀ R' : PacketRequest m n k b) (sign : Bool) (α : PacketLabel m) (hα : α.1 = Fin.last m)
    (h : PacketRequest.NewLabel C (buildInitialSourcePlan C R₀).working
      (buildInitialSourcePlan C R').working sign α) :
    PacketRequest.NewLabel C (buildInitialSourcePlan C R₀).working R' sign α := by
  have key : ∀ u : PacketDomainUse m, u ∈ (buildInitialSourcePlan C R').working.domainUses →
      u.label.1 = Fin.last m → u ∉ (buildInitialSourcePlan C R₀).working.domainUses →
      PacketRequest.NewLabel C (buildInitialSourcePlan C R₀).working R' u.sign u.label := by
    intro u hu hterm hnu
    rcases terminalSourceUse_cases C R' hu hterm with hR | fixed | ⟨t, ht, c, hc, rfl⟩ |
      ⟨t, ht, l, sg, j, matchAt, c, hc, rfl⟩
    · exact Or.inr (Or.inl ⟨u, hR, hnu, rfl, rfl⟩)
    · exact absurd (fixedZeroTerminalUse_planned C fixed R₀) hnu
    · by_cases ht0 : t ∈ (buildInitialSourcePlan C R₀).working.transitions
      · exact absurd ((buildInitialSourcePlan C R₀).child_use t ht0 c hc) hnu
      · have hex := (sourcePrefixTruncation C.tree t.sign t.band t.prefixValues
          t.budget).exact_terms c
        exact Or.inr (Or.inr ⟨t, ht, ht0, c, (hex.mp hc).2, Or.inl ⟨rfl, (hex.mp hc).1, rfl⟩⟩)
    · by_cases ht0 : t ∈ (buildInitialSourcePlan C R₀).working.transitions
      · exact absurd ((buildInitialSourcePlan C R₀).background_child_use l sg j t ht0 matchAt c hc) hnu
      · have hex := (sourcePrefixTruncation (C.backgroundAtlas l).tree sg j 0
          t.budget).exact_terms c
        exact Or.inr (Or.inr ⟨t, ht, ht0, c, (hex.mp hc).2, Or.inr ⟨j, l, (hex.mp hc).1, rfl⟩⟩)
  rcases h with ⟨hlab, hnW⟩ | ⟨u, hu, hnu, hus, hul⟩ | ⟨t, ht, hnt, a, ha, hform⟩
  · exact Or.inl ⟨(buildInitialSourcePlan_terminalLabel_iff C R' hα).mp hlab, hnW⟩
  · have hterm : u.label.1 = Fin.last m := by rw [hul]; exact hα
    have hk := key u hu hterm hnu
    rw [hus, hul] at hk
    exact hk
  · exact Or.inr (Or.inr ⟨t, ht, hnt, a, ha, hform⟩)

end Hilbert16.OrdinaryPacketPackages
