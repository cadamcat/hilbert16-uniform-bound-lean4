import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.NewLabelDomains
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.Retest.FormalArray
/-!
# The band demand of an owning symbol fits item by item

Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127,280–313.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint
open Filter
open Classical
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-! ## The items of the band demand -/

private lemma mem_bandTransitions {i : Fin m} {R : PacketRequest m n k b}
    {t : TransitionRequest m} :
    t ∈ bandTransitions i R ↔ t ∈ R.transitions ∧ t.band = i := by
  simp [bandTransitions]

private lemma bandTransitions_mem {i : Fin m} {R : PacketRequest m n k b}
    {t : TransitionRequest m} (h : t ∈ bandTransitions i R) : t ∈ R.transitions :=
  (mem_bandTransitions.mp h).1

private lemma bandTransitions_band {i : Fin m} {R : PacketRequest m n k b}
    {t : TransitionRequest m} (h : t ∈ bandTransitions i R) : t.band = i :=
  (mem_bandTransitions.mp h).2

private lemma mem_symbolDemand_transitions {C : PacketCore Tag F n b} {i : Fin m}
    {hi : i.val + 1 < m} {R : PacketRequest m n k b} {t : TransitionRequest m}
    (h : t ∈ (symbolDemand C i hi R).transitions) :
    t ∈ bandTransitions i R ∨ ∃ t' ∈ bandTransitions i R, t ∈ symbolExtraTransitions t' := by
  simpa only [symbolDemand, List.mem_append, List.mem_flatMap] using h

private lemma bandTransitions_demand_mem {C : PacketCore Tag F n b} {i : Fin m}
    {hi : i.val + 1 < m} {L : PacketRequest m n k b} {t : TransitionRequest m}
    (h : t ∈ bandTransitions i L) : t ∈ (symbolDemand C i hi L).transitions := by
  simp only [symbolDemand, List.mem_append]
  exact Or.inl h

private lemma deeper_demand_mem {C : PacketCore Tag F n b} {i : Fin m}
    {hi : i.val + 1 < m} {L : PacketRequest m n k b} {t t' : TransitionRequest m}
    (h : t ∈ bandTransitions i L) (ht : t' ∈ symbolExtraTransitions t) :
    t' ∈ (symbolDemand C i hi L).transitions := by
  simp only [symbolDemand, List.mem_append]
  exact Or.inr (List.mem_flatMap.mpr ⟨t, h, ht⟩)

private lemma mem_symbolDemand_labels {C : PacketCore Tag F n b} {i : Fin m}
    {hi : i.val + 1 < m} {R : PacketRequest m n k b} {x : Bool × PacketLabel m}
    (h : x ∈ (symbolDemand C i hi R).labels) :
    (x ∈ R.labels ∧ x.2.1.val = i.val) ∨ x = (true, ⟨i.castSucc, 0⟩) ∨
      x = (false, ⟨i.castSucc, 0⟩) := by
  have h' := h
  simp only [symbolDemand, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
    Finset.mem_singleton] at h'
  exact h'

private lemma mem_symbolDemand_labels_mem {C : PacketCore Tag F n b} {i : Fin m}
    {hi : i.val + 1 < m} {R : PacketRequest m n k b} {x : Bool × PacketLabel m}
    (hx : x ∈ R.labels) (hb : x.2.1.val = i.val) : x ∈ (symbolDemand C i hi R).labels := by
  simp only [symbolDemand, Finset.mem_union, Finset.mem_filter]
  exact Or.inl ⟨hx, hb⟩

private lemma root_true_mem_labels (C : PacketCore Tag F n b) (i : Fin m)
    (hi : i.val + 1 < m) (R : PacketRequest m n k b) :
    (true, ⟨i.castSucc, 0⟩) ∈ (symbolDemand C i hi R).labels := by
  have h : (symbolDemand C i hi R).labels =
      R.labels.filter (fun x => x.2.1.val = i.val) ∪
        {(true, ⟨i.castSucc, 0⟩), (false, ⟨i.castSucc, 0⟩)} := rfl
  rw [h, Finset.mem_union]
  exact Or.inr (by simp)

private lemma root_false_mem_labels (C : PacketCore Tag F n b) (i : Fin m)
    (hi : i.val + 1 < m) (R : PacketRequest m n k b) :
    (false, ⟨i.castSucc, 0⟩) ∈ (symbolDemand C i hi R).labels := by
  have h : (symbolDemand C i hi R).labels =
      R.labels.filter (fun x => x.2.1.val = i.val) ∪
        {(true, ⟨i.castSucc, 0⟩), (false, ⟨i.castSucc, 0⟩)} := rfl
  rw [h, Finset.mem_union]
  exact Or.inr (by simp)

private lemma mem_symbolDemand_uses {C : PacketCore Tag F n b} {i : Fin m}
    {hi : i.val + 1 < m} {R : PacketRequest m n k b} {u : PacketDomainUse m}
    (h : u ∈ (symbolDemand C i hi R).domainUses) :
    (u ∈ R.domainUses ∧ u.label.1.val = i.val) ∨ u ∈ symbolBackgroundUses C i hi R := by
  have h' := h
  simp only [symbolDemand, List.mem_append, List.mem_filter, decide_eq_true_eq] at h'
  exact h'

/-- The band use of the zero-prefix background of one node. -/
private def bandBackgroundUse (i : Fin m) (sl : Bool × Fin m) : PacketDomainUse m :=
  { sign := sl.1, label := ⟨i.castSucc, 0⟩, backgroundNode := some sl.2, owner := i,
    region := .band }

/-- The fringe use of one background child of a band transition. -/
private def fringeBackgroundUse (i : Fin m) (sl : Bool × Fin m) (a : ℝ) : PacketDomainUse m :=
  { sign := sl.1, label := PacketLabel.child i 0 a, backgroundNode := some sl.2, owner := i,
    region := .fringe }

/-- The background uses generated by one band transition. -/
private def symbolTransitionBackgroundUses (C : PacketCore Tag F n b) (i : Fin m)
    (t : TransitionRequest m) : List (PacketDomainUse m) :=
  (Finset.univ : Finset (Bool × Fin m)).toList.flatMap fun sl =>
    (((C.backgroundAtlas sl.2).tree.children_left_finite true i 0
        (max 0 (t.budget + 1) + 1)).union
      ((C.backgroundAtlas sl.2).tree.children_left_finite false i 0
        (max 0 (t.budget + 1) + 1))).toFinset.toList.map fun a =>
      fringeBackgroundUse i sl a

private lemma mem_symbolTransitionBackgroundUses {C : PacketCore Tag F n b} {i : Fin m}
    {t : TransitionRequest m} {u : PacketDomainUse m} :
    u ∈ symbolTransitionBackgroundUses C i t ↔
      ∃ (sl : Bool × Fin m) (a : ℝ),
        ((a ∈ (C.backgroundAtlas sl.2).tree.children true i 0 ∧
            a ≤ max 0 (t.budget + 1) + 1) ∨
          (a ∈ (C.backgroundAtlas sl.2).tree.children false i 0 ∧
            a ≤ max 0 (t.budget + 1) + 1)) ∧
          fringeBackgroundUse i sl a = u := by
  unfold symbolTransitionBackgroundUses
  simp only [List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
    Set.Finite.mem_toFinset, Set.mem_union, Set.mem_inter_iff, Set.mem_Iic]

private lemma mem_symbolBackgroundUses {C : PacketCore Tag F n b} {i : Fin m}
    {hi : i.val + 1 < m} {R : PacketRequest m n k b} {u : PacketDomainUse m}
    (h : u ∈ symbolBackgroundUses C i hi R) :
    (∃ sl : Bool × Fin m, u = bandBackgroundUse i sl) ∨
      ∃ t ∈ bandTransitions i R, u ∈ symbolTransitionBackgroundUses C i t := by
  have heq : symbolBackgroundUses C i hi R =
      ((Finset.univ : Finset (Bool × Fin m)).toList.map fun sl => bandBackgroundUse i sl) ++
        (bandTransitions i R).flatMap (symbolTransitionBackgroundUses C i) := rfl
  rw [heq] at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨sl, -, hsl⟩ := List.mem_map.mp h
    exact Or.inl ⟨sl, hsl.symm⟩
  · exact Or.inr (List.mem_flatMap.mp h)

private lemma fixed_background_uses_mem {C : PacketCore Tag F n b} {i : Fin m}
    {hi : i.val + 1 < m} {R : PacketRequest m n k b} {u : PacketDomainUse m}
    {sl : Bool × Fin m} (h : u = bandBackgroundUse i sl) :
    u ∈ (symbolDemand C i hi R).domainUses := by
  rw [h]
  simp only [symbolDemand, List.mem_append]
  exact Or.inr (List.mem_append_left _
    (List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ sl))))

private lemma backgroundUses_label_val_lt {C : PacketCore Tag F n b} {i : Fin m}
    {hi : i.val + 1 < m} {R : PacketRequest m n k b} {u : PacketDomainUse m}
    (hu : u ∈ symbolBackgroundUses C i hi R) : u.label.1.val < m := by
  rcases mem_symbolBackgroundUses hu with ⟨sl, hsl⟩ | ⟨t, -, hgen⟩
  · rw [hsl]
    unfold bandBackgroundUse
    show i.val < m
    exact i.isLt
  · rw [mem_symbolTransitionBackgroundUses] at hgen
    obtain ⟨sl, a, -, rfl⟩ := hgen
    unfold fringeBackgroundUse
    show i.val + 1 < m
    exact hi

private lemma symbolTransitionBackgroundUses_mono {C : PacketCore Tag F n b} {i : Fin m}
    {t : TransitionRequest m} {B : ℝ} (hB : t.budget ≤ B) :
    ∀ u ∈ symbolTransitionBackgroundUses C i t,
      u ∈ symbolTransitionBackgroundUses C i { t with budget := B } := by
  intro u hu
  rw [mem_symbolTransitionBackgroundUses] at hu ⊢
  have h : max 0 (t.budget + 1) + 1 ≤ max 0 (B + 1) + 1 := by
    have h' : max 0 (t.budget + 1) ≤ max 0 (B + 1) := max_le_max le_rfl (by linarith)
    linarith
  obtain ⟨sl, a, (⟨ha, haM⟩ | ⟨ha, haM⟩), rfl⟩ := hu
  · exact ⟨sl, a, Or.inl ⟨ha, le_trans haM h⟩, rfl⟩
  · exact ⟨sl, a, Or.inr ⟨ha, le_trans haM h⟩, rfl⟩

/-! ## The terminal window of a transition -/

/-- The coefficient domain of a terminal label pair, and the whole space for a pair that is not
terminal. -/
private def terminalPairDomain (C : PacketCore Tag F n b) (p : Bool × PacketLabel m) :
    Set (ComplexSpace n) :=
  if h : p.2.1 = Fin.last m then (C.coefficient p.1 (p.2.terminalExponent h)).domain
  else Set.univ

private lemma terminalPairDomain_nhds (C : PacketCore Tag F n b) (p : Bool × PacketLabel m) :
    terminalPairDomain C p ∈ 𝓝 (fun j => (b j : ℂ)) := by
  unfold terminalPairDomain
  split
  · rename_i h
    exact IsOpen.mem_nhds (C.coefficient p.1 (p.2.terminalExponent h)).domain_open
      (C.coefficient p.1 (p.2.terminalExponent h)).contains_germ
  · exact Filter.univ_mem

/-- The terminal label pairs of the window of a transition: the children below one more than its
budget of the primitive tree at its prefix and of every background tree at the zero prefix. -/
private def symbolWindowPairs (C : PacketCore Tag F n b) (t : TransitionRequest m) :
    Finset (Bool × PacketLabel m) :=
  ((Finset.univ : Finset Bool).biUnion fun sign =>
      (C.tree.children_left_finite sign t.band t.prefixValues (max 0 t.budget + 1)).toFinset.image
        fun a => (sign, PacketLabel.child t.band t.prefixValues a)) ∪
    ((Finset.univ : Finset (Fin m × Fin m)).biUnion fun jl =>
      (Finset.univ : Finset Bool).biUnion fun sign =>
        ((C.backgroundAtlas jl.2).tree.children_left_finite sign jl.1 0
          (max 0 t.budget + 1)).toFinset.image fun a => (sign, PacketLabel.child jl.1 0 a))

private lemma mem_symbolWindowPairs {C : PacketCore Tag F n b} {t : TransitionRequest m}
    {p : Bool × PacketLabel m} :
    p ∈ symbolWindowPairs C t ↔
      (∃ a : ℝ, a ∈ C.tree.children p.1 t.band t.prefixValues ∧ a ≤ max 0 t.budget + 1 ∧
          p.2 = PacketLabel.child t.band t.prefixValues a) ∨
        (∃ (j l : Fin m) (a : ℝ), a ∈ (C.backgroundAtlas l).tree.children p.1 j 0 ∧
          a ≤ max 0 t.budget + 1 ∧ p.2 = PacketLabel.child j 0 a) := by
  rw [symbolWindowPairs, Finset.mem_union]
  constructor
  · rintro (h | h)
    · obtain ⟨sign, -, h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨a, ha, hp⟩ := Finset.mem_image.mp h
      rw [Set.Finite.mem_toFinset] at ha
      obtain ⟨hp1, hp2⟩ := Prod.ext_iff.mp hp
      exact Or.inl ⟨a, by rw [← hp1]; exact ha.1, ha.2, hp2.symm⟩
    · obtain ⟨jl, -, h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨sign, -, h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨a, ha, hp⟩ := Finset.mem_image.mp h
      rw [Set.Finite.mem_toFinset] at ha
      obtain ⟨hp1, hp2⟩ := Prod.ext_iff.mp hp
      exact Or.inr ⟨jl.1, jl.2, a, by rw [← hp1]; exact ha.1, ha.2, hp2.symm⟩
  · rintro (⟨a, ha, haM, hp⟩ | ⟨j, l, a, ha, haM, hp⟩)
    · refine Or.inl (Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _, ?_⟩)
      exact Finset.mem_image.mpr ⟨a, by rw [Set.Finite.mem_toFinset]; exact ⟨ha, haM⟩,
        Prod.ext rfl hp.symm⟩
    · refine Or.inr (Finset.mem_biUnion.mpr ⟨(j, l), Finset.mem_univ _, ?_⟩)
      exact Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨a, by rw [Set.Finite.mem_toFinset]; exact ⟨ha, haM⟩,
          Prod.ext rfl hp.symm⟩⟩

private lemma symbolWindowPairs_mono {C : PacketCore Tag F n b} {t : TransitionRequest m}
    {B : ℝ} (hB : t.budget ≤ B) :
    ∀ p ∈ symbolWindowPairs C t, p ∈ symbolWindowPairs C { t with budget := B } := by
  intro p hp
  rw [mem_symbolWindowPairs] at hp ⊢
  have hM : max 0 t.budget + 1 ≤ max 0 B + 1 := by
    have h : max 0 t.budget ≤ max 0 B := max_le_max le_rfl (by linarith)
    linarith
  rcases hp with ⟨a, ha, haM, hp⟩ | ⟨j, l, a, ha, haM, hp⟩
  · exact Or.inl ⟨a, ha, le_trans haM hM, hp⟩
  · exact Or.inr ⟨j, l, a, ha, le_trans haM hM, hp⟩

/-- The coefficient domains of the terminal label pairs of the window of a transition. -/
private def symbolWindowDomains (C : PacketCore Tag F n b) (t : TransitionRequest m) :
    List (Set (ComplexSpace n)) :=
  (symbolWindowPairs C t).toList.map (terminalPairDomain C)

private lemma symbolWindowDomains_eq (C : PacketCore Tag F n b) (t : TransitionRequest m) :
    symbolWindowDomains C t = (symbolWindowPairs C t).toList.map (terminalPairDomain C) := rfl

private lemma symbolWindowDomains_nhds (C : PacketCore Tag F n b) (t : TransitionRequest m) :
    ∀ U ∈ symbolWindowDomains C t, U ∈ 𝓝 (fun j => (b j : ℂ)) := by
  intro U hU
  rw [symbolWindowDomains_eq] at hU
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hU
  exact terminalPairDomain_nhds C p

private lemma symbolWindowDomains_mono {C : PacketCore Tag F n b} {t : TransitionRequest m}
    {B : ℝ} (hB : t.budget ≤ B) :
    ∀ U ∈ symbolWindowDomains C t, U ∈ symbolWindowDomains C { t with budget := B } := by
  intro U hU
  rw [symbolWindowDomains_eq] at hU ⊢
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hU
  exact List.mem_map.mpr
    ⟨p, Finset.mem_toList.mpr (symbolWindowPairs_mono hB p (Finset.mem_toList.mp hp)), rfl⟩

private lemma mem_symbolWindowDomains_of {C : PacketCore Tag F n b} {t : TransitionRequest m}
    {sign : Bool} {α : PacketLabel m} {a : ℝ} (hα : α.1 = Fin.last m)
    (hM : a ≤ max 0 t.budget + 1)
    (hcase : (t.sign = sign ∧ a ∈ C.tree.children sign t.band t.prefixValues ∧
        α = PacketLabel.child t.band t.prefixValues a) ∨
      ∃ j l : Fin m, a ∈ (C.backgroundAtlas l).tree.children sign j 0 ∧
        α = PacketLabel.child j 0 a) :
    (C.coefficient sign (α.terminalExponent hα)).domain ∈ symbolWindowDomains C t := by
  rw [symbolWindowDomains_eq]
  refine List.mem_map.mpr ⟨(sign, α), ?_, ?_⟩
  · rw [Finset.mem_toList, mem_symbolWindowPairs]
    rcases hcase with ⟨-, hchild, heq⟩ | ⟨j, l, hchild, heq⟩
    · exact Or.inl ⟨a, hchild, hM, heq⟩
    · exact Or.inr ⟨j, l, a, hchild, hM, heq⟩
  · unfold terminalPairDomain
    rw [dite_eq_left hα]

/-- The coefficient domain of a terminal label pair is in the list `labelTerminalDomains` of the
pair. -/
private lemma mem_labelTerminalDomains_self {C : PacketCore Tag F n b} {sign : Bool}
    {α : PacketLabel m} (hα : α.1 = Fin.last m) :
    (C.coefficient sign (α.terminalExponent hα)).domain ∈
      PacketRequest.labelTerminalDomains C (sign, α) := by
  unfold PacketRequest.labelTerminalDomains
  rw [dite_eq_left hα]
  exact List.mem_singleton_self _

/-! ## The item lists of the symbol demand -/

/-- The extra transitions have the incremented budget and keep their
own signs and prefixes when the original budget is raised.
Source: 04-calculus.tex:101–109,141–158,288–313. -/
private theorem symbolExtraTransitions_budget {t u : TransitionRequest m}
    (hu : u ∈ symbolExtraTransitions t) (B : ℝ) :
    u.budget = t.budget + 1 ∧
      {u with budget := B + 1} ∈ symbolExtraTransitions {t with budget := B} := by
  simp only [symbolExtraTransitions, List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
  rcases hu with rfl | rfl | rfl
  · exact ⟨rfl, Or.inl rfl⟩
  · exact ⟨rfl, Or.inr (Or.inl rfl)⟩
  · exact ⟨rfl, Or.inr (Or.inr rfl)⟩

/-- Each extra expansion contributes its window and its transition domains.
Source: 03-separation.tex:91–112 and 04-calculus.tex:101–109,141–158,288–313. -/
private def symbolItemTransition (C : PacketCore Tag F n b) (i : Fin m)
    (t : TransitionRequest m) : List (Set (ComplexSpace n)) :=
  symbolWindowDomains C t ++
    ((symbolExtraTransitions t).flatMap fun u => symbolWindowDomains C u ++ C.transitionDomains u) ++
    (symbolTransitionBackgroundUses C i t).flatMap fun u => C.useDomains u

/- Sketch. Mirror the `_nhds` facts of the same lists in this file with `IsOpen`: coefficient
domains by `OrdinaryCoefficient.domain_open`, balls by `Metric.isOpen_ball`, base lists by
`ItemDomainLists.baseTransition_open`, `baseLabel_open`, `baseUse_open` and the `PacketCore`
openness laws (Blueprint/FlagCalculus/DemandItemFits.lean, PacketRealizations.lean).
source: 03-separation.tex:91–112; 04-calculus.tex:46–77.
constants: none. -/

/-- A terminal coefficient domain is open, and the whole space used for a nonterminal pair is open. -/
private lemma terminalPairDomain_open (C : PacketCore Tag F n b) (p : Bool × PacketLabel m) :
    IsOpen (terminalPairDomain C p) := by
  unfold terminalPairDomain
  split
  · rename_i h
    exact (C.coefficient p.1 (p.2.terminalExponent h)).domain_open
  · exact isOpen_univ

/-- Every coefficient domain listed for the window of a transition is open. -/
private lemma symbolWindowDomains_open (C : PacketCore Tag F n b) (t : TransitionRequest m) :
    ∀ U ∈ symbolWindowDomains C t, IsOpen U := by
  intro U hU
  rw [symbolWindowDomains_eq] at hU
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hU
  exact terminalPairDomain_open C p

/-- Every listed domain is open. Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
private theorem symbolItemTransition_open (C : PacketCore Tag F n b) (i : Fin m) :
    ∀ (t : TransitionRequest m) (U : Set (ComplexSpace n)), U ∈ symbolItemTransition C i t → IsOpen U := by
  intro t U hU
  unfold symbolItemTransition at hU
  simp only [List.mem_append] at hU
  rcases hU with (hU | hU) | hU
  · exact symbolWindowDomains_open C t U hU
  · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hU
    rcases List.mem_append.mp hu with window | dom
    · exact symbolWindowDomains_open C u U window
    · exact C.transitionDomains_open u U dom
  · obtain ⟨u, -, hu⟩ := List.mem_flatMap.mp hU
    exact C.useDomains_open u U hu

/-- The item lists of the symbol demand. -/
private def symbolItemLists (C : PacketCore Tag F n b) (i : Fin m) : ItemDomainLists m n b where
  transition := symbolItemTransition C i
  label _ := []
  use _ := []
  transition_nhds := by
    intro t U hU
    change U ∈ symbolItemTransition C i t at hU
    unfold symbolItemTransition at hU
    simp only [List.mem_append] at hU
    rcases hU with (hU | hU) | hU
    · exact symbolWindowDomains_nhds C t U hU
    · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hU
      rcases List.mem_append.mp hu with window | dom
      · exact symbolWindowDomains_nhds C u U window
      · exact C.transitionDomains_nhds u U dom
    · obtain ⟨u, -, hu⟩ := List.mem_flatMap.mp hU
      exact C.useDomains_nhds u U hu
  label_nhds := by
    intro x U hU
    exact absurd hU List.not_mem_nil
  use_nhds := by
    intro u U hU
    exact absurd hU List.not_mem_nil
  transition_open := symbolItemTransition_open C i
  label_open := by
    intro x U hU
    exact absurd hU List.not_mem_nil
  use_open := by
    intro u U hU
    exact absurd hU List.not_mem_nil
  transition_budget := by
    intro t B U hB hU
    change U ∈ symbolItemTransition C i t at hU
    unfold symbolItemTransition at hU ⊢
    simp only [List.mem_append] at hU ⊢
    rcases hU with (hU | hU) | hU
    · exact Or.inl (Or.inl (symbolWindowDomains_mono hB U hU))
    · obtain ⟨u, hu, hU⟩ := List.mem_flatMap.mp hU
      obtain ⟨budget, keep⟩ := symbolExtraTransitions_budget hu B
      have inc : u.budget ≤ B + 1 := budget.le.trans (by linarith)
      refine Or.inl (Or.inr (List.mem_flatMap.mpr ⟨_, keep, ?_⟩))
      rcases List.mem_append.mp hU with window | dom
      · exact List.mem_append_left _ (symbolWindowDomains_mono inc U window)
      · exact List.mem_append_right _ (C.transitionDomains_budget u (B + 1) U inc dom)
    · obtain ⟨u, hu, hU⟩ := List.mem_flatMap.mp hU
      exact Or.inr (List.mem_flatMap.mpr
        ⟨u, symbolTransitionBackgroundUses_mono hB u hu, hU⟩)

private lemma mem_itemLists_window {C : PacketCore Tag F n b} {i : Fin m}
    {t : TransitionRequest m} {U : Set (ComplexSpace n)}
    (hU : U ∈ symbolWindowDomains C t) : U ∈ (symbolItemLists C i).transition t := by
  have h : (symbolItemLists C i).transition t = symbolItemTransition C i t := rfl
  rw [h]
  unfold symbolItemTransition
  simp only [List.mem_append]
  exact Or.inl (Or.inl hU)

private lemma mem_itemLists_extra {C : PacketCore Tag F n b} {i : Fin m}
    {t u : TransitionRequest m} {U : Set (ComplexSpace n)} (hu : u ∈ symbolExtraTransitions t)
    (hU : U ∈ symbolWindowDomains C u ++ C.transitionDomains u) :
    U ∈ (symbolItemLists C i).transition t := by
  change U ∈ symbolItemTransition C i t
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, hu, hU⟩))

private lemma mem_itemLists_useDomains {C : PacketCore Tag F n b} {i : Fin m}
    {t : TransitionRequest m} {u : PacketDomainUse m}
    (hu : u ∈ symbolTransitionBackgroundUses C i t) {U : Set (ComplexSpace n)}
    (hU : U ∈ C.useDomains u) : U ∈ (symbolItemLists C i).transition t := by
  have h : (symbolItemLists C i).transition t = symbolItemTransition C i t := rfl
  rw [h]
  unfold symbolItemTransition
  simp only [List.mem_append]
  exact Or.inr (List.mem_flatMap.mpr ⟨u, hu, hU⟩)

/-! ## The base lists of an item -/

private lemma mem_baseTransition_transition (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {t : TransitionRequest m} {U : Set (ComplexSpace n)} (hU : U ∈ X.transition t) :
    U ∈ X.baseTransition C t := by
  unfold ItemDomainLists.baseTransition
  simp only [List.mem_append]
  exact Or.inr hU

private lemma mem_baseTransition_transitionDomains (C : PacketCore Tag F n b)
    (X : ItemDomainLists m n b) {t : TransitionRequest m} {U : Set (ComplexSpace n)}
    (hU : U ∈ C.transitionDomains t) : U ∈ X.baseTransition C t := by
  unfold ItemDomainLists.baseTransition
  simp only [List.mem_append]
  exact Or.inl (Or.inr hU)

private lemma mem_baseLabel_terminal (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {x : Bool × PacketLabel m} {U : Set (ComplexSpace n)}
    (hU : U ∈ PacketRequest.labelTerminalDomains C x) : U ∈ X.baseLabel C x := by
  unfold ItemDomainLists.baseLabel
  simp only [List.mem_append]
  exact Or.inl (Or.inl hU)

private lemma mem_baseLabel_own (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {x : Bool × PacketLabel m} {U : Set (ComplexSpace n)} (hU : U ∈ C.labelDomains x) :
    U ∈ X.baseLabel C x := by
  unfold ItemDomainLists.baseLabel
  simp only [List.mem_append]
  exact Or.inl (Or.inr hU)

private lemma mem_baseUse_terminal (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {u : PacketDomainUse m} {U : Set (ComplexSpace n)}
    (hU : U ∈ PacketRequest.labelTerminalDomains C (u.sign, u.label)) :
    U ∈ X.baseUse C u := by
  unfold ItemDomainLists.baseUse
  simp only [List.mem_append]
  exact Or.inl (Or.inl hU)

private lemma mem_baseUse_own (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {u : PacketDomainUse m} {U : Set (ComplexSpace n)} (hU : U ∈ C.useDomains u) :
    U ∈ X.baseUse C u := by
  unfold ItemDomainLists.baseUse
  simp only [List.mem_append]
  exact Or.inl (Or.inr hU)

/- Proof sketch. `symbolDemand C i hi R` (SymbolDemand.lean:56) is `{ R with … }`: the band-`i` labels with the two roots, the band-`i` uses with `symbolBackgroundUses` (fixed root background uses, and per band transition the background children below `max 0 (t.budget + 1) + 1`), and the band transitions and the three expansions of each; the room and requirements are `R`'s. Lists: for a transition `t` at band `i`, the base lists of each extra expansion and of the background uses it generates (their labels' coefficient domains); empty otherwise. Budget: the background children grow with the budget. Part 4: the rooms are those of `L`, `R`. Choose `X` item by item: for a transition, label pair or use `x`, the base lists (`ItemDomainLists.baseTransition`, `baseLabel`, `baseUse` of `C` and the nested tails' lists) of every base item the demand generates from `x` alone, and the balls of its room cuts (below). Each builder of the demand is a union, append, filter or flatMap over the request's labels, uses and transitions and fixed data (the atlases, the trees' children below a transition's budget, fixed root labels and background uses), so the generated items of one item are a finite list (`children_left_finite`), independent of the request, growing with a transition's budget (the windows `a < max 0 t.budget + 1` grow), and every listed set is a coefficient domain (`domain_open`, `contains_germ`), a base core's listed set (its nhds field), or a ball. Parts 1–3: a base item of the later demand that the earlier one lacks is generated by an item of `R` that `L` lacks (an item of `L` generates the same base items in both demands, the fixed items are in both): use `PacketRequest.newLabel_domain_mem` (Blueprint/Pending/NewLabelDomains.lean) for part 1. Part 2: the builders add no ordinary domain requirement beyond the request's (`{ R with … }` keeps the list; `unionReq` appends the parts' lists).
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127,280–313. -/
/-- The band demand of an owning symbol fits item by item on lists chosen once.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127,280–313. -/
theorem symbolDemand_itemFits (C : PacketCore Tag F n b) (i : Fin m) (hi : i.val + 1 < m) :
    ∃ X : ItemDomainLists m n b, ∀ L R : PacketRequest m n k b, L.Refines R →
      DemandItemFits C X L R (symbolDemand C i hi L) (symbolDemand C i hi R) := by
  classical
  refine ⟨symbolItemLists C i, ?_⟩
  intro L R _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sign α hα hnew
    rcases hnew with ⟨hP', hP⟩ | ⟨u, huP', huP, rfl, rfl⟩ | ⟨t, htP', htP, a, ha, hcase⟩
    · rcases mem_symbolDemand_labels hP' with ⟨hRlab, hband⟩ | hroot | hroot
      · have hLlab : (sign, α) ∉ L.labels := by
          intro hL
          exact hP (mem_symbolDemand_labels_mem hL hband)
        exact Or.inr (Or.inl ⟨(sign, α), hRlab, hLlab,
          mem_baseLabel_terminal C _ (mem_labelTerminalDomains_self hα)⟩)
      · exact absurd (by rw [hroot]; exact root_true_mem_labels C i hi L) hP
      · exact absurd (by rw [hroot]; exact root_false_mem_labels C i hi L) hP
    · rcases mem_symbolDemand_uses huP' with ⟨hRu, hband⟩ | hbg
      · have hLu : u ∉ L.domainUses := by
          intro hL
          exact huP (by
            simp only [symbolDemand, List.mem_append, List.mem_filter, decide_eq_true_eq]
            exact Or.inl ⟨hL, hband⟩)
        exact Or.inr (Or.inr ⟨u, hRu, hLu,
          mem_baseUse_terminal C _ (mem_labelTerminalDomains_self hα)⟩)
      · have hlt := backgroundUses_label_val_lt hbg
        have hlast : u.label.1.val = m := by rw [hα]; rfl
        omega
    · rcases mem_symbolDemand_transitions htP' with htR | ⟨t', ht'R, hdeq⟩
      · have htL : t ∉ L.transitions := by
          intro hL
          exact htP (bandTransitions_demand_mem
            (mem_bandTransitions.mpr ⟨hL, bandTransitions_band htR⟩))
        exact Or.inl ⟨t, bandTransitions_mem htR, htL, mem_baseTransition_transition C _
          (mem_itemLists_window (mem_symbolWindowDomains_of hα (le_of_lt ha) hcase))⟩
      · have ht'L : t' ∉ L.transitions := by
          intro hL
          exact htP (deeper_demand_mem
            (mem_bandTransitions.mpr ⟨hL, bandTransitions_band ht'R⟩) hdeq)
        refine Or.inl ⟨t', bandTransitions_mem ht'R, ht'L, ?_⟩
        exact mem_baseTransition_transition C _ (mem_itemLists_extra hdeq
          (List.mem_append_left _ (mem_symbolWindowDomains_of hα (le_of_lt ha) hcase)))
  · intro U hU _ hUR
    exact absurd hU hUR
  · intro U hU
    rcases hU with ⟨t, htP', htP, hUt⟩ | ⟨x, hxP', hxP, hUx⟩ | ⟨u, huP', huP, hUu⟩
    · rcases mem_symbolDemand_transitions htP' with htR | ⟨t', ht'R, hdeq⟩
      · have htL : t ∉ L.transitions := by
          intro hL
          exact htP (bandTransitions_demand_mem
            (mem_bandTransitions.mpr ⟨hL, bandTransitions_band htR⟩))
        exact Or.inl ⟨t, bandTransitions_mem htR, htL,
          mem_baseTransition_transitionDomains C _ hUt⟩
      · have ht'L : t' ∉ L.transitions := by
          intro hL
          exact htP (deeper_demand_mem
            (mem_bandTransitions.mpr ⟨hL, bandTransitions_band ht'R⟩) hdeq)
        refine Or.inl ⟨t', bandTransitions_mem ht'R, ht'L, ?_⟩
        exact mem_baseTransition_transition C _ (mem_itemLists_extra hdeq
          (List.mem_append_right _ hUt))
    · rcases mem_symbolDemand_labels hxP' with ⟨hRx, hband⟩ | hroot | hroot
      · have hLx : x ∉ L.labels := by
          intro hL
          exact hxP (mem_symbolDemand_labels_mem hL hband)
        exact Or.inr (Or.inl ⟨x, hRx, hLx, mem_baseLabel_own C _ hUx⟩)
      · exact absurd (by rw [hroot]; exact root_true_mem_labels C i hi L) hxP
      · exact absurd (by rw [hroot]; exact root_false_mem_labels C i hi L) hxP
    · rcases mem_symbolDemand_uses huP' with ⟨hRu, hband⟩ | hbg
      · have hLu : u ∉ L.domainUses := by
          intro hL
          exact huP (by
            simp only [symbolDemand, List.mem_append, List.mem_filter, decide_eq_true_eq]
            exact Or.inl ⟨hL, hband⟩)
        exact Or.inr (Or.inr ⟨u, hRu, hLu, mem_baseUse_own C _ hUu⟩)
      · rcases mem_symbolBackgroundUses hbg with ⟨sl, hsl⟩ | ⟨t, htR, hgen⟩
        · exact absurd (fixed_background_uses_mem hsl) huP
        · have htL : t ∉ L.transitions := by
            intro hL
            exact huP (by
              simp only [symbolDemand, List.mem_append]
              exact Or.inr (List.mem_append_right _ (List.mem_flatMap.mpr
                ⟨t, mem_bandTransitions.mpr ⟨hL, bandTransitions_band htR⟩, hgen⟩)))
          exact Or.inl ⟨t, bandTransitions_mem htR, htL,
            mem_baseTransition_transition C _ (mem_itemLists_useDomains hgen hUu)⟩
  · intro V W hV hW _ _
    exact ⟨fun x hx => hV hx.2, fun x hx => hW hx.2⟩

end Hilbert16.OwningSymbols
