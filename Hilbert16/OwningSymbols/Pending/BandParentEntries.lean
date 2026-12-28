import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.AncestorsAnnounced
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.ChildAncestorProjectionCheck
import Hilbert16.OwningSymbols.Pending.BandHeldRead
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.Pending.RequestUnderPrefix
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.Tails
/-! # The common entering prefixes of a band and its coefficient tails

Source: 03-separation.tex:132–147 and 04-calculus.tex:141–158,280–304.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint
open private childDemand demandParts joinReqs_refines_base joinReqs_refines_part bandDemand_loose
  from Hilbert16.OwningSymbols.Pending.BandTailCore

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}
  {π : Space i.val} {g : Bool → LiftedFunction Tag (n + k)} {BD : BandData C D i hi π g}
  {BA : BandAtlas BD}

/-- A signed prefix at the parent band is paid through its finite list of
entries or through a label in the request itself. -/
def BandEntryPaid (i : Fin m) (entries : Finset (Bool × Space i.val)) (R : PacketRequest m n k b)
    (sign : Bool) (α : PacketLabel m) (depth : i.val ≤ α.1.val) : Prop :=
  (sign, (labelAtDepth α i.val depth).2) ∈ entries ∨
    (sign, labelAtDepth α i.val depth) ∈ R.labels

/-- The factor prefixes used by the children of a band. The root demand
includes the same finite list for all finite requests and child exponents. -/
structure BandParentEntries (RE : BandRootEstimates BA) where
  entries : Finset (Bool × Space i.val)
  listed : ∀ R (hR : PrefixTailRequest i π R) x, x ∈ entries →
    (x.1, ⟨i.castSucc, x.2⟩) ∈ (RE.demand R hR).labels
  childLabel : ∀ a R x, x ∈ (childDemand BD a R).labels → x.2.1.val ≠ m →
    ∀ depth : i.val < x.2.1.val, BandEntryPaid i entries R x.1 x.2 depth.le
  childUse : ∀ a R u, u ∈ (childDemand BD a R).domainUses → u.Owned →
    ∀ depth : i.val ≤ u.label.1.val, BandEntryPaid i entries R u.sign u.label depth
  childTransition : ∀ a R t, t ∈ (childDemand BD a R).transitions →
    ∀ depth : i.val < t.band.val,
      BandEntryPaid i entries R t.sign ⟨t.band.castSucc, t.prefixValues⟩ depth.le

/-- The two signed parent roots cover the prefix of each child item used
at the entering band. Coverage of earlier items belongs to the old request. -/
def BandParentEntries.of_childrenUnderPrefixAtOrBeyond (RE : BandRootEstimates BA)
    (labels : ∀ a R x, x ∈ (childDemand BD a R).labels → x.2.1.val ≠ m →
      i.val < x.2.1.val → UnderPrefix i π x.2)
    (uses : ∀ a R u, u ∈ (childDemand BD a R).domainUses → u.Owned →
      i.val ≤ u.label.1.val → UnderPrefix i π u.label)
    (transitions : ∀ a R t, t ∈ (childDemand BD a R).transitions →
      i.val < t.band.val → UnderPrefix i π (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m)) :
    BandParentEntries RE := by
  classical
  let entries : Finset (Bool × Space i.val) := {(true, π), (false, π)}
  have paid (R : PacketRequest m n k b) (sign : Bool) (α : PacketLabel m)
      (inside : UnderPrefix i π α) (depth : i.val ≤ α.1.val) :
      BandEntryPaid i entries R sign α depth := by
    left
    have same : (labelAtDepth α i.val depth).2 = π := funext inside.choose_spec
    rw [same]
    cases sign
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))
    · exact Finset.mem_insert_self _ _
  refine ⟨entries, ?_, ?_, ?_, ?_⟩
  · intro R hR x mem
    simp only [entries, Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with rfl | rfl
    · exact RE.demand_root R hR true
    · exact RE.demand_root R hR false
  · intro a R x mem nonterminal depth
    exact paid R x.1 x.2 (labels a R x mem nonterminal depth) depth.le
  · intro a R u mem owned depth
    exact paid R u.sign u.label (uses a R u mem owned depth) depth
  · intro a R t mem depth
    exact paid R t.sign _ (transitions a R t mem depth) depth.le

/-- When every child reads below the parent's prefix, the two signed root
labels already pay the common finite list. -/
def BandParentEntries.of_underPrefix (RE : BandRootEstimates BA)
    (under : ∀ a R, RequestUnderPrefix i π (childDemand BD a R)) : BandParentEntries RE :=
  BandParentEntries.of_childrenUnderPrefixAtOrBeyond RE
    (fun a R x mem _ _ => (under a R).labels x mem)
    (fun a R u mem _ _ => (under a R).uses u mem)
    (fun a R t mem _ => (under a R).transitions t mem)

/-- At a held join immediately before the band, a prefix listed in the later
input is present in the old input. The band's finite entries are present in
every root demand. -/
theorem BandParentEntries.keepsEntry {RE : BandRootEstimates BA} (P : BandParentEntries RE)
    {L R : PacketRequest m n k b} (hL : PrefixTailRequest i π L)
    (kept : HeldItemsCovered L R) {j : Fin m} (join : j ∈ L.retainedJoins)
    (entry : i.val = j.val + 1) {sign : Bool} {α : PacketLabel m} {depth : i.val ≤ α.1.val}
    (paid : BandEntryPaid i P.entries R sign α depth) :
    (sign, labelAtDepth α i.val depth) ∈ (bandDemand BA RE L hL).labels := by
  rcases paid with fixed | input
  · have included : RE.demand L hL ∈ demandParts BA RE L hL := List.mem_cons_self
    have root := P.listed L hL _ fixed
    exact (joinReqs_refines_part (tailRequested i π L) _ included).1 root
  · have covered := kept.labels j join (sign, labelAtDepth α i.val depth) input (Or.inl entry.le)
    exact (joinReqs_refines_base (tailRequested i π L) (demandParts BA RE L hL)).1
      ((tailRequested_refines i π L).1 covered)

/-- Equal depths give the same restricted label. -/
private theorem labelAtDepth_congr (α : PacketLabel m) {d e : ℕ} (same : d = e)
    {hd : d ≤ α.1.val} {he : e ≤ α.1.val} :
    labelAtDepth α d hd = labelAtDepth α e he := by
  subst e
  rfl

/-- At the entering band the parent's list pays the child prefixes in
any earlier request containing the old band demand. -/
theorem BandParentEntries.childKeepsEntryIn {RE : BandRootEstimates BA} (P : BandParentEntries RE)
    {L R Z : PacketRequest m n k b} (hL : PrefixTailRequest i π L)
    (kept : HeldItemsCovered L R)
    (old : (bandDemand BA RE L hL).Refines Z)
    {j : Fin m} (join : j ∈ L.retainedJoins) (entry : i.val = j.val + 1)
    {a : ℝ} (terminal : ∀ l ∈ (childDemand BD a R).labels, l.2.1.val = m → l ∈ Z.labels) :
    let child := childDemand BD a R
    (∀ x ∈ child.labels, x ∉ Z.labels → ∀ deeper : j.val + 1 < x.2.1.val,
      (x.1, enteringPrefix j x.2 deeper) ∈ Z.labels) ∧
    (∀ u ∈ child.domainUses, u ∉ Z.domainUses → u.Owned → j < u.owner →
      let entryLabel := labelAtDepth u.label (min u.label.1.val (j.val + 1)) (min_le_left _ _)
      entryLabel.2 = 0 ∨ (u.sign, entryLabel) ∈ Z.labels) ∧
    (∀ t ∈ child.transitions, t ∉ Z.transitions → ∀ deeper : j.val + 1 < t.band.val,
      (t.sign, enteringPrefix j ⟨t.band.castSucc, t.prefixValues⟩ deeper) ∈ Z.labels) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x asked fresh deeper
    have nonterminal : x.2.1.val ≠ m := fun atLeaf => fresh (terminal x asked atLeaf)
    have depth : i.val < x.2.1.val := entry.symm ▸ deeper
    change (x.1, labelAtDepth x.2 (j.val + 1) deeper.le) ∈ _
    rw [labelAtDepth_congr x.2 entry.symm (he := depth.le)]
    exact old.1 (P.keepsEntry hL kept join entry (P.childLabel a R x asked nonterminal depth))
  · intro u asked _ owned owner
    have leDepth : u.owner.val ≤ u.label.1.val := by
      rcases owned with same | ⟨step, _⟩ | last
      · exact same.le
      · exact (Nat.le_succ _).trans step.le
      · exact u.owner.isLt.le.trans_eq last.symm
    have atBand : i.val ≤ u.owner.val := entry.trans_le (Nat.succ_le_of_lt (Fin.lt_def.mp owner))
    have depth := atBand.trans leDepth
    have clipped : min u.label.1.val (j.val + 1) = i.val :=
      (min_eq_right (entry ▸ depth)).trans entry.symm
    right
    rw [labelAtDepth_congr u.label clipped (he := depth)]
    exact old.1 (P.keepsEntry hL kept join entry (P.childUse a R u asked owned depth))
  · intro t asked _ deeper
    have depth : i.val < t.band.val := entry.symm ▸ deeper
    change (t.sign, labelAtDepth ⟨t.band.castSucc, t.prefixValues⟩ (j.val + 1) deeper.le) ∈ _
    rw [labelAtDepth_congr _ entry.symm (he := depth.le)]
    exact old.1 (P.keepsEntry hL kept join entry (P.childTransition a R t asked depth))

/-- At the entering band, the common parent list pays the labels, uses and
transitions coming from a selected child. A terminal label is already paid
by the held-item condition. -/
theorem BandParentEntries.childKeepsEntry {RE : BandRootEstimates BA} (P : BandParentEntries RE)
    {L R : PacketRequest m n k b} (hL : PrefixTailRequest i π L) (hR : PrefixTailRequest i π R)
    (kept : HeldItemsCovered L R)
    (covered : HeldItemsCovered (bandDemand BA RE L hL) (bandDemand BA RE R hR))
    {j : Fin m} (join : j ∈ L.retainedJoins) (entry : i.val = j.val + 1)
    {a : ℝ} (active : a ∈ bandChildKeys i R) :
    let base := bandDemand BA RE L hL
    let child := childDemand BD a R
    (∀ x ∈ child.labels, x ∉ base.labels → ∀ deeper : j.val + 1 < x.2.1.val,
      (x.1, enteringPrefix j x.2 deeper) ∈ base.labels) ∧
    (∀ u ∈ child.domainUses, u ∉ base.domainUses → u.Owned → j < u.owner →
      let entryLabel := labelAtDepth u.label (min u.label.1.val (j.val + 1)) (min_le_left _ _)
      entryLabel.2 = 0 ∨ (u.sign, entryLabel) ∈ base.labels) ∧
    (∀ t ∈ child.transitions, t ∉ base.transitions → ∀ deeper : j.val + 1 < t.band.val,
      (t.sign, enteringPrefix j ⟨t.band.castSucc, t.prefixValues⟩ deeper) ∈ base.labels) := by
  have oldJoin : j ∈ (bandDemand BA RE L hL).retainedJoins :=
    (bandDemand_loose BA RE L hL).retainedJoins.symm ▸ join
  have included : childDemand BD a R ∈ demandParts BA RE R hR :=
    List.mem_cons_of_mem _ (List.mem_map_of_mem active)
  have part := joinReqs_refines_part (tailRequested i π R) _ included
  exact P.childKeepsEntryIn hL kept (PacketRequest.refines_refl _) join entry
    (fun l asked atLeaf => covered.labels j oldJoin l (part.1 asked) (Or.inr atLeaf))

#print axioms BandParentEntries.of_underPrefix
#print axioms BandParentEntries.keepsEntry
#print axioms BandParentEntries.childKeepsEntry

end Hilbert16.OwningSymbols
