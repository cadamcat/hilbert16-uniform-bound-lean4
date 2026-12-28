import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.AncestorsAnnounced
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.ChildAncestorProjectionCheck
import Hilbert16.OwningSymbols.Pending.BandHeldRead
import Hilbert16.OwningSymbols.Pending.BandParentEntries
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.Tails
import Hilbert16.OwningSymbols.WordsItemsKept
/-! # Held entering prefixes in a grafted band demand

Source: 03-separation.tex:132–147 and 04-calculus.tex:141–158,280–304.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint
open private inChild_atDepth from Hilbert16.OwningSymbols.ChildAncestorProjectionCheck
open private childDemand demandParts joinReqs_refines_base joinReqs_refines_part bandDemand_loose
  childDemand_sameShape joinReqs joinReqs_mem_labels joinReqs_mem_uses joinReqs_mem_transitions transInChild
  from Hilbert16.OwningSymbols.Pending.BandTailCore

variable {m n k : ℕ} {b : Space n}

/-- At one held join each new owned occurrence can use the zero prefix or an
old signed label. New deeper listed labels and transitions use old labels. -/
def OwnedEntryPrefixesAt (j : Fin m) (L R : PacketRequest m n k b) : Prop :=
  (∀ x ∈ R.labels, x ∉ L.labels → ∀ deeper : j.val + 1 < x.2.1.val,
    (x.1, enteringPrefix j x.2 deeper) ∈ L.labels) ∧
  (∀ u ∈ R.domainUses, u ∉ L.domainUses → u.Owned → j < u.owner →
    let entry := labelAtDepth u.label (min u.label.1.val (j.val + 1)) (min_le_left _ _)
    entry.2 = 0 ∨ (u.sign, entry) ∈ L.labels) ∧
  (∀ t ∈ R.transitions, t ∉ L.transitions → ∀ deeper : j.val + 1 < t.band.val,
    (t.sign, enteringPrefix j ⟨t.band.castSucc, t.prefixValues⟩ deeper) ∈ L.labels)

/-- Held entering prefixes of all owned occurrences of a finite request. -/
def HeldOwnedEntryPrefixes (L R : PacketRequest m n k b) : Prop :=
  ∀ j ∈ L.retainedJoins, OwnedEntryPrefixesAt j L R

/-- The entering prefixes of the owned occurrences are the third clause of
the held guard. -/
theorem heldOwnedEntryPrefixes_iff {L R : PacketRequest m n k b} :
    HeldOwnedEntryPrefixes L R ↔ Hilbert16.Blueprint.HeldEntryPrefixes L R := Iff.rfl

/-- A zero main occurrence can select its child once the earlier preparation
supplies that same zero label. This pays the prefix read by child selection. -/
theorem HeldOwnedEntryPrefixes.mainEntries {L R : PacketRequest m n k b}
    (h : HeldOwnedEntryPrefixes L R) (guarded : TailUsesGuarded R)
    (zeroListed : ∀ j ∈ L.retainedJoins, ∀ u ∈ R.domainUses, u ∉ L.domainUses →
      u.backgroundNode = none → j < u.owner →
      let entry := labelAtDepth u.label (min u.label.1.val (j.val + 1)) (min_le_left _ _)
      entry.2 = 0 → (u.sign, entry) ∈ L.labels) : HeldMainEntryPrefixes L R := by
  intro j join
  obtain ⟨labels, uses, transitions⟩ := h j join
  refine ⟨labels, ?_, transitions⟩
  intro u asked fresh main owner
  exact (uses u asked fresh (guarded u asked main) owner).elim
    (zeroListed j join u asked fresh main owner) id

private theorem OwnedEntryPrefixesAt.monoEarlier {j : Fin m} {L R P : PacketRequest m n k b}
    (h : OwnedEntryPrefixesAt j L R) (refines : L.Refines P) : OwnedEntryPrefixesAt j P R := by
  obtain ⟨labels, uses, transitions⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro l asked fresh depth
    exact refines.1 (labels l asked (fun old => fresh (refines.1 old)) depth)
  · intro u used fresh owned owner
    exact (uses u used (fun old => fresh (refines.2.2.2.1 u old)) owned owner).imp id
      (fun old => refines.1 old)
  · intro t asked fresh depth
    exact refines.1 (transitions t asked (fun old => fresh (refines.2.2.2.2.2.2.1 t old)) depth)

private theorem tailRequested_keepsOwnedEntryPrefixesAt {j : Fin m} {L R : PacketRequest m n k b}
    (p : Fin m) (π : Space p.val) (h : OwnedEntryPrefixesAt j L R) :
    OwnedEntryPrefixesAt j (tailRequested p π L) (tailRequested p π R) := by
  obtain ⟨labels, uses, transitions⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro l asked fresh depth
    rcases Finset.mem_union.mp asked with original | root
    · exact Finset.mem_union_left _ (labels l original
        (fun old => fresh (Finset.mem_union_left _ old)) depth)
    · exact (fresh (Finset.mem_union_right _ root)).elim
  · intro u asked fresh owned owner
    exact (uses u asked fresh owned owner).imp id (Finset.mem_union_left _)
  · intro t asked fresh depth
    exact Finset.mem_union_left _ (transitions t asked fresh depth)

private theorem childReq_keepsOwnedEntryPrefixesAt {L R : PacketRequest m n k b}
    (i j : Fin m) (π : Space i.val) (a : ℝ) (before : i ≤ j) (h : OwnedEntryPrefixesAt j L R) :
    OwnedEntryPrefixesAt j (childReq i π a L) (childReq i π a R) := by
  classical
  obtain ⟨labels, uses, transitions⟩ := h
  have within : i.val < j.val + 1 := Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp before)
  refine ⟨?_, ?_, ?_⟩
  · intro l asked fresh depth
    obtain ⟨selected, inside⟩ := Finset.mem_filter.mp asked
    have old : l ∉ L.labels := fun mem => fresh (Finset.mem_filter.mpr ⟨mem, inside⟩)
    exact Finset.mem_filter.mpr ⟨labels l selected old depth, inChild_atDepth inside within depth.le⟩
  · intro u asked fresh owned owner
    obtain ⟨selected, inside⟩ := List.mem_filter.mp asked
    have old : u ∉ L.domainUses := fun mem => fresh (List.mem_filter.mpr ⟨mem, inside⟩)
    have inChild : InChild i π a u.label :=
      ((of_decide_eq_true inside) : u.backgroundNode = none ∧ InChild i π a u.label).2
    exact (uses u selected old owned owner).imp id (fun listed => Finset.mem_filter.mpr
      ⟨listed, inChild_atDepth inChild (Nat.lt_min.mpr ⟨inChild.choose, within⟩) (min_le_left _ _)⟩)
  · intro t asked fresh depth
    obtain ⟨selected, inside⟩ := List.mem_filter.mp asked
    have old : t ∉ L.transitions := fun mem => fresh (List.mem_filter.mpr ⟨mem, inside⟩)
    have inChild : InChild i π a ⟨t.band.castSucc, t.prefixValues⟩ :=
      show transInChild i π a t from of_decide_eq_true inside
    exact Finset.mem_filter.mpr
      ⟨transitions t selected old depth, inChild_atDepth inChild within depth.le⟩

private theorem ownedEntryPrefixesAt_joinReqs {j : Fin m} {L base : PacketRequest m n k b}
    {parts : List (PacketRequest m n k b)}
    (baseCovered : OwnedEntryPrefixesAt j L base)
    (partsCovered : ∀ p ∈ parts, OwnedEntryPrefixesAt j L p) :
    OwnedEntryPrefixesAt j L (joinReqs base parts) := by
  obtain ⟨labels, uses, transitions⟩ := baseCovered
  refine ⟨?_, ?_, ?_⟩
  · intro l asked fresh depth
    rcases (joinReqs_mem_labels _ _ _).mp asked with root | ⟨part, included, inPart⟩
    · exact labels l root fresh depth
    · exact (partsCovered part included).1 l inPart fresh depth
  · intro u asked fresh owned owner
    rcases (joinReqs_mem_uses _ _ _).mp asked with root | ⟨part, included, inPart⟩
    · exact uses u root fresh owned owner
    · exact (partsCovered part included).2.1 u inPart fresh owned owner
  · intro t asked fresh depth
    rcases (joinReqs_mem_transitions _ _ _).mp asked with root | ⟨part, included, inPart⟩
    · exact transitions t root fresh depth
    · exact (partsCovered part included).2.2 t inPart fresh depth

variable {Tag : Type} {F : FlagSignature m k} {C : PacketCore Tag F n b} {D : PacketData C}
  {i : Fin m} {hi : i.val + 1 < m} {π : Space i.val} {g : Bool → LiftedFunction Tag (n + k)}
  {BD : BandData C D i hi π g}

/-- The held demands at a single retained join agree with their restriction
to that join. -/
private theorem heldDemandsKept_atJoin {L R : PacketRequest m n k b}
    (kept : WordsItemsKept L R) {j : Fin m} (join : j ∈ L.retainedJoins) :
    WordsItemsKept { L with retainedJoins := {j} } R := by
  have inherited : ∀ k ∈ ({j} : Finset (Fin m)), k ∈ L.retainedJoins := by
    intro k mem
    exact (Finset.mem_singleton.mp mem).symm ▸ join
  have active := kept.1 ⟨j, join⟩
  refine ⟨fun _ => active, ?_, ?_, ?_, ?_, ?_⟩
  · intro k mem
    exact kept.2.labels k (inherited k mem)
  · intro k mem
    exact kept.2.uses k (inherited k mem)
  · intro k mem
    exact kept.2.normalizations k (inherited k mem)
  · intro k mem
    exact kept.2.transitions k (inherited k mem)
  · intro k mem
    exact kept.2.earlierTransitions k (inherited k mem)

/-- A band demand preserves the owned entering prefixes at a held join.
Each recursive child is asked for this prefix receipt at the same join. -/
theorem bandDemand_keepsOwnedEntryPrefixesAt (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (parent : BandParentEntries RE)
    {L R : PacketRequest m n k b} (hL : PrefixTailRequest i π L) (hR : PrefixTailRequest i π R)
    (kept : WordsItemsKept L R) {j : Fin m} (joined : j ∈ L.retainedJoins)
    (main : HeldMainEntryPrefixesAt j L R) (input : OwnedEntryPrefixesAt j L R)
    (rootPrefixes : OwnedEntryPrefixesAt j (RE.demand L hL) (RE.demand R hR))
    (childPrefixes : ∀ a ∈ bandChildKeys i L, a ∈ bandChildKeys i R → i ≤ j →
      OwnedEntryPrefixesAt j (childReq i π a L) (childReq i π a R) →
        OwnedEntryPrefixesAt j (childDemand BD a L) (childDemand BD a R))
    (covered : HeldItemsCovered (bandDemand BA RE L hL) (bandDemand BA RE R hR)) :
    OwnedEntryPrefixesAt j (bandDemand BA RE L hL) (bandDemand BA RE R hR) := by
  let oldAtJoin := { L with retainedJoins := {j} }
  have single : j ∈ oldAtJoin.retainedJoins := Finset.mem_singleton_self j
  have atJoin : WordsItemsKept oldAtJoin R := heldDemandsKept_atJoin kept joined
  have onlyShape : oldAtJoin.SameGrowthShape L := ⟨rfl, rfl, rfl, rfl⟩
  have baseL := joinReqs_refines_base (tailRequested i π L) (demandParts BA RE L hL)
  have base := tailRequested_keepsOwnedEntryPrefixesAt i π input
  refine ownedEntryPrefixesAt_joinReqs (base.monoEarlier baseL) ?_
  intro P part
  simp only [demandParts, List.mem_cons, List.mem_map] at part
  rcases part with rfl | ⟨a, active, rfl⟩
  · have prior : RE.demand L hL ∈ demandParts BA RE L hL := List.mem_cons_self
    exact rootPrefixes.monoEarlier (joinReqs_refines_part _ _ prior)
  · by_cases before : i ≤ j
    · have old : a ∈ bandChildKeys i L := bandChildKeys_kept (L := oldAtJoin) single before atJoin.2 main active
      have prior : childDemand BD a L ∈ demandParts BA RE L hL :=
        List.mem_cons_of_mem _ (List.mem_map_of_mem old)
      have restricted := childReq_keepsOwnedEntryPrefixesAt i j π a before input
      exact (childPrefixes a old active before restricted).monoEarlier
        (joinReqs_refines_part _ _ prior)
    · have previous : j.val + 1 ≤ i.val := lt_of_not_ge before
      rcases lt_or_eq_of_le previous with earlier | atEntry
      · have onlyPrefix : PrefixTailRequest i π oldAtJoin := hL
        have old : a ∈ bandChildKeys i L :=
          bandChildKeys_kept_belowEntry (L := oldAtJoin) onlyPrefix single earlier atJoin.2 main active
        have prior : childDemand BD a L ∈ demandParts BA RE L hL :=
          List.mem_cons_of_mem _ (List.mem_map_of_mem old)
        have partRefines := joinReqs_refines_part (tailRequested i π L) _ prior
        obtain ⟨subsetLabels, subsetUses, subsetTransitions⟩ :=
          childDemand_included_beforeEntry BD onlyPrefix atJoin main single earlier a
        obtain ⟨labels, uses, transitions, _⟩ := childDemand_sameShape BD a onlyShape
        exact ⟨fun l mem fresh _ => (fresh (partRefines.1 (labels ▸ subsetLabels mem))).elim,
          fun u mem fresh _ _ => (fresh (partRefines.2.2.2.1 u (uses ▸ subsetUses mem))).elim,
          fun t mem fresh _ => (fresh (partRefines.2.2.2.2.2.2.1 t
            (transitions ▸ subsetTransitions mem))).elim⟩
      · exact parent.childKeepsEntry hL hR kept.2 covered joined atEntry.symm active

/-- A band demand reads the parent's list at the entering join and the
selected child's prefix information at later joins. At earlier joins no
new child items occur. -/
theorem bandDemand_keepsOwnedEntryPrefixes (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (parent : BandParentEntries RE)
    {L R : PacketRequest m n k b} (hL : PrefixTailRequest i π L) (hR : PrefixTailRequest i π R)
    (kept : WordsItemsKept L R) (main : HeldMainEntryPrefixes L R)
    (input : HeldOwnedEntryPrefixes L R)
    (rootPrefixes : HeldOwnedEntryPrefixes (RE.demand L hL) (RE.demand R hR))
    (childPrefixes : ∀ a ∈ bandChildKeys i L, a ∈ bandChildKeys i R →
      ∀ j ∈ L.retainedJoins, i ≤ j →
      OwnedEntryPrefixesAt j (childReq i π a L) (childReq i π a R) →
        OwnedEntryPrefixesAt j (childDemand BD a L) (childDemand BD a R))
    (covered : HeldItemsCovered (bandDemand BA RE L hL) (bandDemand BA RE R hR)) :
    HeldOwnedEntryPrefixes (bandDemand BA RE L hL) (bandDemand BA RE R hR) := by
  intro j hj
  have joined : j ∈ L.retainedJoins := (bandDemand_loose BA RE L hL).retainedJoins ▸ hj
  have baseL := joinReqs_refines_base (tailRequested i π L) (demandParts BA RE L hL)
  have base := tailRequested_keepsOwnedEntryPrefixesAt i π (input j joined)
  refine ownedEntryPrefixesAt_joinReqs (base.monoEarlier baseL) ?_
  intro P part
  simp only [demandParts, List.mem_cons, List.mem_map] at part
  rcases part with rfl | ⟨a, active, rfl⟩
  · have rootJoin : j ∈ (RE.demand L hL).retainedJoins :=
      (RE.demand_loose L hL).retainedJoins.symm ▸ joined
    have prior : RE.demand L hL ∈ demandParts BA RE L hL := List.mem_cons_self
    exact (rootPrefixes j rootJoin).monoEarlier (joinReqs_refines_part _ _ prior)
  · by_cases before : i ≤ j
    · have old := bandChildKeys_kept joined before kept.2 main active
      have prior : childDemand BD a L ∈ demandParts BA RE L hL :=
        List.mem_cons_of_mem _ (List.mem_map_of_mem old)
      have restricted := childReq_keepsOwnedEntryPrefixesAt i j π a before (input j joined)
      exact (childPrefixes a old active j joined before restricted).monoEarlier
        (joinReqs_refines_part _ _ prior)
    · have previous : j.val + 1 ≤ i.val := lt_of_not_ge before
      rcases lt_or_eq_of_le previous with earlier | atEntry
      · have old := bandChildKeys_kept_belowEntry hL joined earlier kept.2 main active
        have prior : childDemand BD a L ∈ demandParts BA RE L hL :=
          List.mem_cons_of_mem _ (List.mem_map_of_mem old)
        have partRefines := joinReqs_refines_part (tailRequested i π L) _ prior
        obtain ⟨subsetLabels, subsetUses, subsetTransitions⟩ :=
          childDemand_included_beforeEntry BD hL kept main joined earlier a
        exact ⟨fun l mem fresh _ => (fresh (partRefines.1 (subsetLabels mem))).elim,
          fun u mem fresh _ _ => (fresh (partRefines.2.2.2.1 u (subsetUses mem))).elim,
          fun t mem fresh _ => (fresh (partRefines.2.2.2.2.2.2.1 t (subsetTransitions mem))).elim⟩
      · exact parent.childKeepsEntry hL hR kept.2 covered joined atEntry.symm active

#print axioms HeldOwnedEntryPrefixes.mainEntries
#print axioms bandDemand_keepsOwnedEntryPrefixesAt
#print axioms bandDemand_keepsOwnedEntryPrefixes

end Hilbert16.OwningSymbols
