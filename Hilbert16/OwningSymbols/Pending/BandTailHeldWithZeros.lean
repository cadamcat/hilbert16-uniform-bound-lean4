import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.ChildAncestorProjectionCheck
import Hilbert16.OwningSymbols.Pending.BandHeldRead
import Hilbert16.OwningSymbols.Pending.BandHeldWithZeros
import Hilbert16.OwningSymbols.Pending.BandOwnedEntriesInAmbient
import Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes
import Hilbert16.OwningSymbols.Pending.BandParentEntries
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.Pending.BandTailHeldEntries
import Hilbert16.OwningSymbols.Pending.BandTerminalOrigins
import Hilbert16.OwningSymbols.Pending.BandUseOrigins
import Hilbert16.OwningSymbols.Pending.ChildRequestHeld
import Hilbert16.OwningSymbols.Tails
import Hilbert16.OwningSymbols.WordsItemsKept
/-! # Held preparation laws in the fixed zero request of a packet

Source: 03-separation.tex:132–147 and 04-calculus.tex:141–158,280–304.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint
open private childDemand demandParts childReq_isPrefix joinReqs_refines_part joinReqs_mem_labels joinReqs_mem_uses
  from Hilbert16.OwningSymbols.Pending.BandTailCore
open private withZeros_keepsRefinement from Hilbert16.OwningSymbols.Pending.BandHeldWithZeros
open private heldDemandsKept_atJoin OwnedEntryPrefixesAt.monoEarlier
  from Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes
open private OwnedEntryPrefixesAt.sameEarlier from Hilbert16.OwningSymbols.Pending.BandTailHeldEntries

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p i : Fin m}
  {ρ : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}

/-- Source preparations use the fixed zero items of the core and the
reached finite request. Each earlier nonfixed use keeps the owner and
region of an original occurrence. -/
structure PacketTailCore.HeldWithZeros (T : PacketTailCore C D p ρ g) : Prop where
  covered : ∀ {L R} (hL : PrefixTailRequest p ρ L) (hR : PrefixTailRequest p ρ R),
    (∀ u ∈ R.domainUses, u.backgroundNode = none) → WordsItemsKept L R →
    (∀ j ∈ L.retainedJoins, p ≤ j → HeldMainEntryPrefixesAt j L R) →
    HeldItemsCovered (withZeros C (T.demand L hL)) (T.demand R hR)
  entries : ∀ {L R} (hL : PrefixTailRequest p ρ L) (hR : PrefixTailRequest p ρ R),
    (∀ u ∈ R.domainUses, u.backgroundNode = none) → WordsItemsKept L R →
    HeldItemsCovered (withZeros C (T.demand L hL)) (T.demand R hR) →
    ∀ j ∈ L.retainedJoins, HeldMainEntryPrefixesAt j L R → OwnedEntryPrefixesAt j L R →
      OwnedEntryPrefixesAt j (withZeros C (T.demand L hL)) (T.demand R hR)
  earlierLabels : ∀ R (hR : PrefixTailRequest p ρ R), ∀ l ∈ (T.demand R hR).labels,
    l.2.1.val < p.val → l ∈ fixedZeroLabels m
  terminal : ∀ R (hR : PrefixTailRequest p ρ R), TerminalLabelsFrom R (T.demand R hR)
  earlierUses : ∀ R (hR : PrefixTailRequest p ρ R), ∀ u ∈ (T.demand R hR).domainUses,
    u.owner < p → u ∈ fixedZeroUses C ∨ ∃ v ∈ R.domainUses, v.owner = u.owner ∧ v.region = u.region

private theorem withZeros_sameShape {L R : PacketRequest m n k b} (shape : L.SameGrowthShape R) :
    (withZeros C L).SameGrowthShape (withZeros C R) := by
  classical
  obtain ⟨labels, uses, transitions, words⟩ := shape
  exact ⟨congrArg (fun ls => ls ∪ fixedZeroLabels m) labels,
    congrArg (fun us => us ++ fixedZeroUses C) uses, transitions, words⟩

theorem PacketTailCore.HeldWithZeros.entriesAt {T : PacketTailCore C D p ρ g}
    (laws : T.HeldWithZeros) {L R : PacketRequest m n k b}
    (hL : PrefixTailRequest p ρ L) (hR : PrefixTailRequest p ρ R)
    (onlyMain : ∀ u ∈ R.domainUses, u.backgroundNode = none) (kept : WordsItemsKept L R)
    {j : Fin m} (joined : j ∈ L.retainedJoins) (main : HeldMainEntryPrefixesAt j L R)
    (input : OwnedEntryPrefixesAt j L R) :
    OwnedEntryPrefixesAt j (withZeros C (T.demand L hL)) (T.demand R hR) := by
  let left := { L with retainedJoins := {j} }
  have leftPrefix : PrefixTailRequest p ρ left := hL
  have single : j ∈ left.retainedJoins := Finset.mem_singleton_self j
  have leftKept : WordsItemsKept left R := heldDemandsKept_atJoin kept joined
  have covers := laws.covered leftPrefix hR onlyMain leftKept (fun k member _ => by
    have eq : k = j := Finset.mem_singleton.mp member
    subst k
    exact main)
  have entries := laws.entries leftPrefix hR onlyMain leftKept covers j single main input
  exact OwnedEntryPrefixesAt.sameEarlier
    (withZeros_sameShape (T.demand_sameShape left L leftPrefix hL ⟨rfl, rfl, rfl, rfl⟩)) entries

variable {hi : i.val + 1 < m} {π : Space i.val} {BD : BandData C D i hi π g}

theorem bandTailCoreOf_heldWithZeros (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (parent : BandParentEntries RE)
    (rootCovered : ∀ {L R} (hL : PrefixTailRequest i π L) (hR : PrefixTailRequest i π R),
      WordsItemsKept L R → HeldItemsCovered (RE.demand L hL) (RE.demand R hR))
    (rootEntries : ∀ {L R} (hL : PrefixTailRequest i π L) (hR : PrefixTailRequest i π R),
      HeldItemsCovered L R → ∀ j ∈ L.retainedJoins, OwnedEntryPrefixesAt j L R →
        OwnedEntryPrefixesAt j (RE.demand L hL) (RE.demand R hR))
    (rootUses : ∀ R (hR : PrefixTailRequest i π R), EarlierUsesFrom i R (RE.demand R hR))
    (children : ∀ a, (BD.tail a).HeldWithZeros) : (bandTailCoreOf BA RE).HeldWithZeros := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L R hL hR _ kept announced
    refine bandDemand_heldItemsCovered_withZeros BA RE hL hR kept.2 ?_ (rootCovered hL hR kept)
      ?_ ?_ ?_ ?_
    · intro j joined within a active
      let old := { L with retainedJoins := {j} }
      have single : j ∈ old.retainedJoins := Finset.mem_singleton_self j
      exact bandChildKeys_kept (L := old) single within (heldDemandsKept_atJoin kept joined).2
        (announced j joined within) active
    · intro a _ _
      apply (children a).covered (childReq_isPrefix i hi π a L) (childReq_isPrefix i hi π a R)
        (childReq_onlyMainUses i π a R) (childReq_heldDemandsKept i π a kept)
      intro j joined within
      have above : i ≤ j := le_trans (Fin.le_iff_val_le_val.mpr (Nat.le_succ i.val)) within
      exact childReq_keepsMainEntryPrefixesAt i j π a above (announced j joined above)
    · exact fun a _ => (children a).earlierLabels _ (childReq_isPrefix i hi π a R)
    · exact fun a _ => (children a).terminal _ (childReq_isPrefix i hi π a R)
    · exact fun a _ => (children a).earlierUses _ (childReq_isPrefix i hi π a R)
  · intro L R hL hR _ kept covered j joined main input
    have ambientJoin : j ∈ (withZeros C (bandDemand BA RE L hL)).retainedJoins :=
      ((bandTailCoreOf BA RE).demand_loose L hL).retainedJoins.symm ▸ joined
    refine bandDemand_keepsOwnedEntryPrefixesAt_in_ambient BA RE parent hL hR
      (withZeros_refines C _) kept joined ambientJoin main input
      (rootEntries hL hR kept.2 j joined input) ?_ covered
    intro a selected _ before restricted
    have prior : childDemand BD a L ∈ demandParts BA RE L hL :=
      List.mem_cons_of_mem _ (List.mem_map_of_mem selected)
    have lifted := withZeros_keepsRefinement (C := C) (joinReqs_refines_part (tailRequested i π L) _ prior)
    have childEntries := (children a).entriesAt (childReq_isPrefix i hi π a L) (childReq_isPrefix i hi π a R)
      (childReq_onlyMainUses i π a R) (childReq_heldDemandsKept i π a kept) joined
      (childReq_keepsMainEntryPrefixesAt i j π a before main) restricted
    exact OwnedEntryPrefixesAt.monoEarlier childEntries lifted
  · intro R hR l mem early
    rcases (joinReqs_mem_labels _ _ _).mp mem with base | ⟨request, part, inPart⟩
    · exact (not_lt_of_ge (tailRequested_labelsAtOrAfter hR l base) early).elim
    simp only [demandParts, List.mem_cons, List.mem_map] at part
    rcases part with rfl | ⟨a, _, rfl⟩
    · exact (early.ne ((RE.demand_only R hR).1 l.1 l.2 inPart)).elim
    · exact (children a).earlierLabels _ (childReq_isPrefix i hi π a R) l inPart (early.trans (Nat.lt_succ_self _))
  · intro R hR
    exact bandDemand_terminalLabelsFrom BA RE R hR (fun a _ =>
      (children a).terminal _ (childReq_isPrefix i hi π a R))
  · intro R hR u mem early
    rcases (joinReqs_mem_uses _ _ _).mp mem with base | ⟨request, part, inPart⟩
    · exact Or.inr ⟨u, base, rfl, rfl⟩
    simp only [demandParts, List.mem_cons, List.mem_map] at part
    rcases part with rfl | ⟨a, _, rfl⟩
    · exact Or.inr (rootUses R hR u inPart early)
    · have beforeChild : u.owner < (⟨i.val + 1, hi⟩ : Fin m) :=
        lt_trans early (show i.val < i.val + 1 from Nat.lt_succ_self _)
      exact ((children a).earlierUses _ (childReq_isPrefix i hi π a R) u inPart beforeChild).imp id
        (fun ⟨v, paid, owner, region⟩ => ⟨v, (List.mem_filter.mp paid).1, owner, region⟩)

#print axioms PacketTailCore.HeldWithZeros.entriesAt
#print axioms bandTailCoreOf_heldWithZeros

end Hilbert16.OwningSymbols
