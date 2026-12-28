import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Tails
import Hilbert16.OwningSymbols.WordsItemsKept
/-!
# Labels under a prefix and the demand of a background tail

A label lies under the prefix `π` of band `p` when it is at band `p` or later and
its first `p` exponent coordinates are `π`. A background tail at `⟨p, π⟩` demands
its own root labels and the background uses corresponding to the labels and
uses of the request. Each background use retains its requested owner and region.
Source: 03-separation.tex:62–76,106–109; 04-calculus.tex:101–127,141–158.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The label `α` lies under the prefix `π` of band `p`. -/
def UnderPrefix (p : Fin m) (π : Space p.val) (α : PacketLabel m) : Prop :=
  ∃ h : p.val ≤ α.1.val, ∀ j : Fin p.val, α.2 ⟨j.val, lt_of_lt_of_le j.isLt h⟩ = π j

theorem underPrefix_root (p : Fin m) (π : Space p.val) : UnderPrefix p π ⟨p.castSucc, π⟩ :=
  ⟨le_rfl, fun _ => rfl⟩

/-- The background use of a packet-label use. -/
def PacketDomainUse.toBackground (l : Fin m) (u : PacketDomainUse m) : PacketDomainUse m :=
  { u with backgroundNode := some l }

/-- The band use of the background label of a requested label at a band. -/
def labelBackgroundUse (l : Fin m) (x : Bool × PacketLabel m) : Option (PacketDomainUse m) :=
  if h : x.2.1.val < m then
    some ⟨x.1, x.2, some l, ⟨x.2.1.val, h⟩, .band⟩
  else none

/-- The parent-label band use of a transition. -/
def transitionBackgroundUse (l : Fin m) (t : TransitionRequest m) : PacketDomainUse m :=
  ⟨t.sign, ⟨t.band.castSucc, t.prefixValues⟩, some l, t.band, .band⟩

open Classical in
/-- Terminal coefficients read through main uses enter the finite request for the
ordinary box in 03-separation.tex:91–112 and 04-calculus.tex:46–77,245–313. -/
def backgroundTerminalKeys (uses : List (PacketDomainUse m)) : Finset (Bool × PacketLabel m) :=
  ((uses.filter fun u => decide (u.backgroundNode = none ∧ u.label.1.val = m)).map
    fun u => (u.sign, u.label)).toFinset

/-- Each extra key records an actual main use, as in 04-calculus.tex:95–109. -/
theorem mem_backgroundTerminalKeys {uses : List (PacketDomainUse m)} {x : Bool × PacketLabel m} :
    x ∈ backgroundTerminalKeys uses ↔
      ∃ u ∈ uses, u.backgroundNode = none ∧ u.label.1.val = m ∧ (u.sign, u.label) = x := by
  simp [backgroundTerminalKeys, and_assoc]

/-- These keys are at the terminal level of 04-calculus.tex:245–313. -/
theorem backgroundTerminalKeys_terminal {uses : List (PacketDomainUse m)}
    {x : Bool × PacketLabel m} (h : x ∈ backgroundTerminalKeys uses) : x.2.1.val = m := by
  obtain ⟨u, _, _, ht, rfl⟩ := mem_backgroundTerminalKeys.mp h
  exact ht

/-- A terminal coefficient adds no band use in 04-calculus.tex:95–109,356–402. -/
theorem backgroundTerminalKeys_no_use (l : Fin m) {uses : List (PacketDomainUse m)}
    {x : Bool × PacketLabel m} (h : x ∈ backgroundTerminalKeys uses) :
    labelBackgroundUse l x = none := by
  unfold labelBackgroundUse
  exact dif_neg (not_lt_of_ge (backgroundTerminalKeys_terminal h).ge)

/-- Enlarging the finite request retains each terminal key, 03-separation.tex:91–112. -/
theorem backgroundTerminalKeys_mono {L R : List (PacketDomainUse m)}
    (h : ∀ u ∈ L, u ∈ R) : backgroundTerminalKeys L ⊆ backgroundTerminalKeys R := by
  intro x hx
  obtain ⟨u, hu, hb, ht, he⟩ := mem_backgroundTerminalKeys.mp hx
  exact mem_backgroundTerminalKeys.mpr ⟨u, h u hu, hb, ht, he⟩

/-- The extra uses of a background tail at the selected prefix. -/
def backgroundGeneratedUses (l p : Fin m) (π : Space p.val) (R : PacketRequest m n k b) :
    List (PacketDomainUse m) :=
  ((tailRequested p π R).labels.toList.filterMap (labelBackgroundUse l)) ++
    (R.domainUses.filter (fun u => decide (u.backgroundNode = none))).map
      (PacketDomainUse.toBackground l) ++
    R.transitions.map (transitionBackgroundUse l)

open Classical in
/-- The background request keeps the selected prefix and adds the background uses.
Source: 03-separation.tex:91–112,132–147; 04-calculus.tex:141–158. -/
def backgroundDemand (l p : Fin m) (π : Space p.val) (R : PacketRequest m n k b) :
    PacketRequest m n k b :=
  { tailRequested p π R with
    domainUses := R.domainUses ++
      (backgroundGeneratedUses l p π R).filter (fun u => decide (u ∉ R.domainUses)) }

/-- Terminal raw indices that enter the room cut of a background tail.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,245–313. -/
def backgroundCutLabels (p : Fin m) (π : Space p.val) (R : PacketRequest m n k b) :
    Finset (Bool × PacketLabel m) :=
  (tailRequested p π R).labels ∪ backgroundTerminalKeys R.domainUses

/-- Paid uses of a background demand come from the input or its finite background list. -/
theorem mem_backgroundDemand_uses (l p : Fin m) (π : Space p.val)
    (R : PacketRequest m n k b) (u : PacketDomainUse m) :
    u ∈ (backgroundDemand l p π R).domainUses ↔
      u ∈ R.domainUses ∨ u ∈ backgroundGeneratedUses l p π R := by
  classical
  simp only [backgroundDemand, List.mem_append, List.mem_filter, decide_eq_true_eq]
  tauto

/-- Background uses on held domains come from previously selected labels, uses or transitions.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:141–158. -/
theorem backgroundDemand_heldDemandsKept (l p : Fin m) (π : Space p.val)
    {R Q : PacketRequest m n k b} (kept : WordsItemsKept R Q) :
    WordsItemsKept (backgroundDemand l p π R) (backgroundDemand l p π Q) := by
  classical
  have tail := tailRequested_heldDemandsKept p π kept
  refine ⟨kept.1, tail.2.labels, ?_, kept.2.normalizations,
    tail.2.transitions, kept.2.earlierTransitions⟩
  intro j hj u mem touches
  rw [mem_backgroundDemand_uses] at mem ⊢
  rcases mem with asked | added
  · exact Or.inl (kept.2.uses j hj u asked touches)
  · right
    simp only [backgroundGeneratedUses, List.mem_append] at added ⊢
    rcases added with (listed | copy) | parent
    · obtain ⟨x, hx, value⟩ := List.mem_filterMap.mp listed
      have before : x.2.1.val ≤ j.val + 1 := by
        unfold labelBackgroundUse at value
        split at value
        · cases value
          rcases touches with earlier | ⟨entering, _⟩
          · exact (Fin.le_iff_val_le_val.mp earlier).trans (Nat.le_succ _)
          · exact entering.le
        · contradiction
      have old := tail.2.labels j hj x (Finset.mem_toList.mp hx) (Or.inl before)
      exact Or.inl (Or.inl (List.mem_filterMap.mpr ⟨x, Finset.mem_toList.mpr old, value⟩))
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp copy
      obtain ⟨asked, main⟩ := List.mem_filter.mp hv
      exact Or.inl (Or.inr (List.mem_map.mpr
        ⟨v, List.mem_filter.mpr ⟨kept.2.uses j hj v asked touches, main⟩, rfl⟩))
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp parent
      by_cases old : t ∈ R.transitions
      · exact Or.inr (List.mem_map.mpr ⟨t, old, rfl⟩)
      · have before : t.band.val ≤ j.val + 1 := by
          rcases touches with earlier | ⟨entering, _⟩
          · exact (Fin.le_iff_val_le_val.mp earlier).trans (Nat.le_succ _)
          · exact entering.le
        have announced := kept.2.transitions j hj t ht before old
        exact Or.inl (Or.inl (List.mem_filterMap.mpr
          ⟨(t.sign, ⟨t.band.castSucc, t.prefixValues⟩),
            Finset.mem_toList.mpr (Finset.mem_union_left _ announced),
            by simp [labelBackgroundUse, t.band.isLt, transitionBackgroundUse]⟩))

/-- Repeating the same background preparation preserves the selected items. -/
theorem backgroundDemand_items_idempotent (l p : Fin m) (π : Space p.val)
    (R : PacketRequest m n k b) :
    let W := backgroundDemand l p π R
    (backgroundDemand l p π W).labels = W.labels ∧
      (backgroundDemand l p π W).domainUses = W.domainUses := by
  classical
  intro W
  have labels : (tailRequested p π W).labels = W.labels := by
    change (R.labels ∪ _) ∪ _ = R.labels ∪ _
    rw [Finset.union_assoc, Finset.union_self]
  refine ⟨labels, ?_⟩
  have mainUses : (W.domainUses.filter fun u => decide (u.backgroundNode = none)) =
      (R.domainUses.filter fun u => decide (u.backgroundNode = none)) := by
    have empty : (((backgroundGeneratedUses l p π R).filter fun u => decide (u ∉ R.domainUses)).filter
        fun u => decide (u.backgroundNode = none)) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro u present
      obtain ⟨selected, main⟩ := List.mem_filter.mp present
      obtain ⟨added, _⟩ := List.mem_filter.mp selected
      have isMain : u.backgroundNode = none := of_decide_eq_true main
      simp only [backgroundGeneratedUses, List.mem_append] at added
      rcases added with (listed | copy) | parent
      · obtain ⟨x, _, value⟩ := List.mem_filterMap.mp listed
        unfold labelBackgroundUse at value
        split at value
        · cases value
          cases isMain
        · contradiction
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp copy
        cases isMain
      · obtain ⟨t, _, rfl⟩ := List.mem_map.mp parent
        cases isMain
    change (R.domainUses ++ _).filter _ = _
    rw [List.filter_append, empty, List.append_nil]
  have generated : backgroundGeneratedUses l p π W = backgroundGeneratedUses l p π R := by
    unfold backgroundGeneratedUses
    rw [labels, mainUses]
    rfl
  have paid : ((backgroundGeneratedUses l p π W).filter fun u => decide (u ∉ W.domainUses)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro u mem
    simp only [List.mem_filter, decide_eq_true_eq, generated] at mem
    exact mem.2 ((mem_backgroundDemand_uses l p π R u).mpr (Or.inr mem.1))
  change W.domainUses ++ _ = W.domainUses
  rw [paid, List.append_nil]

#print axioms backgroundDemand_heldDemandsKept
#print axioms backgroundDemand_items_idempotent

end Hilbert16.OwningSymbols
