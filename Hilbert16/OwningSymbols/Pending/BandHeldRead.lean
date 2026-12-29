import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.OwningSymbols.ChildAncestorProjectionCheck
/-! # Held labels and transitions of a band demand

Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:291–304.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint
open private joinReqs demandParts childDemand bandDemand_loose
  joinReqs_mem_labels joinReqs_mem_transitions joinReqs_mem_uses joinReqs_refines_base joinReqs_refines_part
  bandDemand_transitions childReq_isPrefix bandChildKeys_mem_iff transInChild from Hilbert16.OwningSymbols.Pending.BandTailCore

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
  {hi : i.val + 1 < m} {π : Space i.val} {g : Bool → LiftedFunction Tag (n + k)}
  {BD : BandData C D i hi π g}

/-- Origin tracking alone keeps all transitions at and before a held join. -/
theorem bandDemand_keepsEarlierTransitions (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    {L R : PacketRequest m n k b} (hL : PrefixTailRequest i π L) (hR : PrefixTailRequest i π R)
    (kept : HeldItemsCovered L R) (j : Fin m) (joined : j ∈ L.retainedJoins)
    (t : TransitionRequest m) (mem : t ∈ (bandDemand BA RE R hR).transitions)
    (earlier : t.band ≤ j) :
    t ∈ (bandDemand BA RE L hL).transitions := by
  obtain ⟨origin, requested, band, transfer⟩ := bandDemand_transitions BA RE R L hR hL t mem
  exact transfer (kept.earlierTransitions j joined origin requested (band.symm ▸ earlier))

/-- The selected child's input cannot contain any use paid at a held join
when the earlier request did not select that child. -/
theorem childReq_noHeldUse_of_newKey
    {L R : PacketRequest m n k b} {i j : Fin m} {π : Space i.val} {a : ℝ}
    (join : j ∈ L.retainedJoins) (kept : HeldItemsCovered L R) (fresh : a ∉ bandChildKeys i L)
    {u : PacketDomainUse m}
    (touches : u.owner ≤ j ∨ (u.owner.val = j.val + 1 ∧ u.region = .band)) :
    u ∉ (childReq i π a R).domainUses := by
  classical
  intro mem
  obtain ⟨selected, child⟩ := List.mem_filter.mp mem
  obtain ⟨main, depth, _, coord⟩ :=
    (of_decide_eq_true child : u.backgroundNode = none ∧ InChild i π a u.label)
  apply fresh
  exact (bandChildKeys_mem_iff _ _ _).mpr
    (Or.inr (Or.inr ⟨u, kept.uses j join u selected touches, main, depth, coord⟩))

/-- The announced prefixes needed at one particular join. -/
def HeldMainEntryPrefixesAt (j : Fin m) (L R : PacketRequest m n k b) : Prop :=
  HeldMainEntryPrefixes { L with retainedJoins := {j} } R

/-- A request with an earlier held join cannot add items to a child
strictly below the entering band of that join. -/
theorem childDemand_included_beforeEntry (BD : BandData C D i hi π g)
    {L R : PacketRequest m n k b} (hL : PrefixTailRequest i π L)
    (kept : WordsItemsKept L R) (announced : HeldMainEntryPrefixes L R)
    {j : Fin m} (join : j ∈ L.retainedJoins) (earlier : j.val + 1 < i.val) (a : ℝ) :
    (childDemand BD a R).labels ⊆ (childDemand BD a L).labels ∧
    (childDemand BD a R).domainUses ⊆ (childDemand BD a L).domainUses ∧
    (childDemand BD a R).transitions ⊆ (childDemand BD a L).transitions := by
  classical
  let old := childReq i π a L
  let new := childReq i π a R
  obtain ⟨labels, uses, transitions⟩ := announced j join
  have keptLabel : new.labels ⊆ old.labels := by
    intro l mem
    obtain ⟨selected, inside⟩ := Finset.mem_filter.mp mem
    refine Finset.mem_filter.mpr ⟨?_, inside⟩
    by_contra fresh
    have ancestor := labels l selected fresh (earlier.trans inside.choose)
    exact (not_le_of_gt earlier) (hL.1 _ _ ancestor)
  have keptUse : new.domainUses ⊆ old.domainUses := by
    intro u mem
    obtain ⟨selected, inside⟩ := List.mem_filter.mp mem
    refine List.mem_filter.mpr ⟨?_, inside⟩
    by_contra fresh
    have main : u.backgroundNode = none :=
      ((of_decide_eq_true inside) : u.backgroundNode = none ∧ InChild i π a u.label).1
    have owner : j < u.owner :=
      lt_of_not_ge (fun oldOwner => fresh (kept.2.uses j join u selected (Or.inl oldOwner)))
    have ancestor := uses u selected fresh main owner
    exact (not_le_of_gt earlier) ((hL.1 _ _ ancestor).trans (min_le_right _ _))
  have keptTransition : new.transitions ⊆ old.transitions := by
    intro t mem
    obtain ⟨selected, inside⟩ := List.mem_filter.mp mem
    refine List.mem_filter.mpr ⟨?_, inside⟩
    by_contra fresh
    have depth : i.val < t.band.val :=
      (show transInChild i π a t from of_decide_eq_true inside).choose
    have ancestor := transitions t selected fresh (earlier.trans depth)
    exact (not_le_of_gt earlier) (hL.1 _ _ ancestor)
  let comparison : PacketRequest m n k b :=
    { new with
      labels := old.labels
      derivatives := old.derivatives
      derivatives_sublist := old.derivatives_sublist
      domainUses := old.domainUses
      transitions := old.transitions }
  have refines : new.Refines comparison :=
    ⟨keptLabel, subset_rfl, kept.1 ⟨j, join⟩, fun _ mem => keptUse mem, le_rfl,
      fun _ => le_rfl, fun _ mem => keptTransition mem, subset_rfl, le_rfl, le_rfl, le_rfl,
      Set.Subset.rfl, Set.Subset.rfl, fun _ mem => mem⟩
  have hNew := childReq_isPrefix i hi π a R
  have hOld := childReq_isPrefix i hi π a L
  have hCompare : PrefixTailRequest ⟨i.val + 1, hi⟩ (Fin.snoc π a) comparison := hOld
  have prepared := (BD.tail a).demand_mono new comparison hNew hCompare refines
  have shape := (BD.tail a).demand_sameShape comparison old hCompare hOld ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro l mem
    exact shape.1 ▸ prepared.1 mem
  · intro u mem
    exact shape.2.1 ▸ prepared.2.2.2.1 u mem
  · intro t mem
    exact shape.2.2.1 ▸ prepared.2.2.2.2.2.2.1 t mem

end Hilbert16.OwningSymbols
