import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.HeldPreparationLists
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData.Carrier
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData.Requests
import Hilbert16.OwningSymbols.AncestorsAnnounced
import Hilbert16.OwningSymbols.ChildAncestorProjectionCheck
import Hilbert16.OwningSymbols.Pending.BandHeldRead
import Hilbert16.OwningSymbols.Pending.RequestUnderPrefix
import Hilbert16.OwningSymbols.Pending.TailKeepsHeldDemands
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.TailDemandWords
import Hilbert16.OwningSymbols.Tails
import Hilbert16.OwningSymbols.WordsItemsKept
/-! # Held demands of the operational tail's source request

The tail reads the main occurrences at its later labels. The source request
restores the whole finite preparation, whose lists contain the fixed zeros.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:101–127,280–313.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.OperationalLaterTailData

open Hilbert16.Blueprint Hilbert16.OwningSymbols Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
  {g : Bool → LiftedFunction Tag (n + k)} {T : PacketTailCore C D p 0 g}
  {W Y : PacketRequest m n k b}

/-- The later slice of the main occurrences keeps the held words and items.
Source: 03-separation.tex:132–147; 04-calculus.tex:101–127. -/
theorem tailInput_wordsItems (p : Fin m) (kept : HeldDemandsKept W Y) :
    WordsItemsKept (tailInput p W) (tailInput p Y) := by
  classical
  refine ⟨kept.words, ⟨?_, ?_, kept.items.normalizations, ?_, ?_⟩⟩
  · intro j joined x listed near
    obtain ⟨asked, within⟩ := Finset.mem_filter.mp listed
    exact Finset.mem_filter.mpr ⟨kept.items.labels j joined x asked near, within⟩
  · intro j joined u listed near
    obtain ⟨asked, selected⟩ := mem_tailInput_uses.mp listed
    exact mem_tailInput_uses.mpr ⟨kept.items.uses j joined u asked near, selected⟩
  · intro j joined t listed near fresh
    obtain ⟨asked, within⟩ := List.mem_filter.mp listed
    have parent := kept.items.transitions j joined t asked near
      (fun old => fresh (List.mem_filter.mpr ⟨old, within⟩))
    exact Finset.mem_filter.mpr ⟨parent, of_decide_eq_true within⟩
  · intro j joined t listed near
    obtain ⟨asked, within⟩ := List.mem_filter.mp listed
    exact List.mem_filter.mpr ⟨kept.items.earlierTransitions j joined t asked near, within⟩

/-- A shorter prefix of a later label which still reaches the tail's band is a
later label. -/
theorem laterLabel_atDepth {l : PacketLabel m} (later : IsLaterTailLabel p.castSucc l) (d : ℕ)
    (bound : d ≤ l.1.val) (reaches : p.val ≤ d) : IsLaterTailLabel p.castSucc (l.atDepth d bound) :=
  ⟨reaches, fun i below => later.2 ⟨i.val, i.isLt.trans_le bound⟩ below⟩

/-- At a held join next to the tail's band or later, the earlier slice
announces the entering prefix of every main occurrence.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:101–127. -/
theorem tailInput_mainEntriesAt (zeros : ListsFixedZeros C W) (kept : HeldDemandsKept W Y)
    {j : Fin m} (joined : j ∈ W.retainedJoins) (within : p.val ≤ j.val + 1) :
    HeldMainEntryPrefixesAt j (tailInput p W) (tailInput p Y) := by
  classical
  intro j' single
  have same : j' = j := Finset.mem_singleton.mp single
  subst j'
  obtain ⟨labels, uses, transitions⟩ := kept.entries j joined
  refine ⟨?_, ?_, ?_⟩
  · intro x listed fresh deeper
    obtain ⟨asked, later⟩ := Finset.mem_filter.mp listed
    have entry := labels x asked (fun old => fresh (Finset.mem_filter.mpr ⟨old, later⟩)) deeper
    exact Finset.mem_filter.mpr ⟨entry, laterLabel_atDepth later _ deeper.le within⟩
  · intro u listed fresh main after
    obtain ⟨asked, _, later, owned⟩ := mem_tailInput_uses.mp listed
    have entry := uses u asked (fun old => fresh (mem_tailInput_uses.mpr ⟨old, main, later, owned⟩)) owned after
    let d := min u.label.1.val (j.val + 1)
    have reaches : p.val ≤ d := le_min later.1 within
    have below : d < m := (min_le_right _ _).trans_lt ((Nat.succ_le_of_lt (Fin.lt_def.mp after)).trans_lt u.owner.isLt)
    refine Finset.mem_filter.mpr ⟨?_, laterLabel_atDepth later d (min_le_left _ _) reaches⟩
    rcases entry with zero | old
    · have eq : u.label.atDepth d (min_le_left _ _) = (⟨(⟨d, below⟩ : Fin m).castSucc, 0⟩ : PacketLabel m) :=
        Sigma.ext rfl (heq_of_eq zero)
      change (u.sign, u.label.atDepth d (min_le_left _ _)) ∈ W.labels
      rw [eq]
      exact zeros.1 (zeroPrefix_mem_fixedZeroLabels u.sign ⟨d, below⟩)
    · exact old
  · intro t listed fresh deeper
    obtain ⟨asked, selected⟩ := List.mem_filter.mp listed
    have later : IsLaterTailLabel p.castSucc ⟨t.band.castSucc, t.prefixValues⟩ := of_decide_eq_true selected
    have entry := transitions t asked (fun old => fresh (List.mem_filter.mpr ⟨old, selected⟩)) deeper
    exact Finset.mem_filter.mpr ⟨entry,
      laterLabel_atDepth (l := ⟨t.band.castSucc, t.prefixValues⟩) later _ deeper.le within⟩

/-- Every item of the later slice lies below the zero prefix at each band up to
the tail's own. -/
theorem tailInput_underPrefix {a : Fin m} (earlier : a ≤ p) (Y : PacketRequest m n k b) :
    RequestUnderPrefix a 0 (tailInput p Y) := by
  classical
  have below {l : PacketLabel m} (later : IsLaterTailLabel p.castSucc l) : UnderPrefix a 0 l :=
    ⟨(Fin.le_iff_val_le_val.mp earlier).trans later.1,
      fun i => later.2 _ (i.isLt.trans_le (Fin.le_iff_val_le_val.mp earlier))⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x listed
    exact below (Finset.mem_filter.mp listed).2
  · intro u listed
    exact below (mem_tailInput_uses.mp listed).2.2.1
  · intro t listed
    exact below (of_decide_eq_true (List.mem_filter.mp listed).2)

/-- The tail's demand pays its later demand at the held joins. -/
theorem tailInput_demand_held (laws : T.KeepsHeldDemands) (zeros : ListsFixedZeros C W)
    (kept : HeldDemandsKept W Y) :
    HeldPreparationItems (withZeros C (T.demand (tailInput p W) (laterPart_prefix p W)))
      (T.demand (tailInput p Y) (laterPart_prefix p Y)) :=
  laws.demand (L := tailInput p W) (R := tailInput p Y) (laterPart_prefix p W) (laterPart_prefix p Y)
    (fun _ used => (mem_tailInput_uses.mp used).2.1) (tailInput_wordsItems p kept)
    (fun _ joined within => tailInput_mainEntriesAt zeros kept joined within)
    (fun _ earlier => tailInput_underPrefix earlier Y)

/-- An earlier request which lists the prepared items and the tail's demand
pays the whole later source request.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:101–127,291–313. -/
theorem sourceRequest_heldPreparation (laws : T.KeepsHeldDemands) {R O : PacketRequest m n k b}
    (Q : FinitePreparation (C := C) p T.atlas R) (zeros : ListsFixedZeros C W)
    (kept : HeldDemandsKept W Q.plan.working) (lists : ListsItems W O)
    (tail : ListsItems (T.demand (tailInput p W) (laterPart_prefix p W)) O)
    (norms : W.normalizations ⊆ O.normalizations) (joins : O.retainedJoins = W.retainedJoins) :
    HeldPreparationItems O (sourceRequest T Q) := by
  classical
  have loose := T.demand_loose (tailInput p W) (laterPart_prefix p W)
  have first : HeldPreparationItems O Q.plan.working :=
    HeldPreparationItems.monoLists ⟨kept.items, kept.entries⟩ lists norms joins.subset
  have second : HeldPreparationItems O (demand T Q) :=
    (tailInput_demand_held laws zeros kept).unpadLists tail (zeros.of_lists lists)
      (loose.normalizations.subset.trans norms) (joins.trans loose.retainedJoins.symm).subset
  exact first.union second (fun _ => Finset.mem_union.mp) (fun _ => List.mem_append.mp)
    (fun _ => List.mem_append.mp) Finset.Subset.rfl

/-- The raised source request of an earlier preparation keeps the demands of
the later one at every held join.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:101–127,291–313. -/
theorem raisedRequest_heldDemandsKept (laws : T.KeepsHeldDemands) (reads : TailDemandReadsWords T)
    {L R : PacketRequest m n k b} (P : FinitePreparation (C := C) p T.atlas L)
    (Q : FinitePreparation (C := C) p T.atlas R) (zeros : ListsFixedZeros C P.plan.working)
    (kept : HeldDemandsKept P.plan.working Q.plan.working) :
    HeldDemandsKept (raisedRequest T P) (raisedRequest T Q) := by
  have joins : (raisedRequest T P).retainedJoins = P.plan.working.retainedJoins :=
    (source_controls T P).retainedJoins.trans P.controls.retainedJoins.symm
  have source : HeldPreparationItems (raisedRequest T P) (sourceRequest T Q) :=
    sourceRequest_heldPreparation laws Q zeros kept (plan_refines_raised T P).listsItems
      (demand_growth_raised T P).refines.listsItems (plan_refines_raised T P).2.2.2.2.2.2.2.1 joins
  refine ⟨?_, ⟨source.1.labels, source.1.uses, source.1.normalizations, source.1.transitions,
    source.1.earlierTransitions⟩, source.2⟩
  intro held
  exact reads (laterPart_prefix p Q.plan.working) (laterPart_prefix p P.plan.working)
    (R := tailRequest T Q) (Q := tailRequest T P) (kept.words (joins ▸ held))

#print axioms tailInput_demand_held
#print axioms sourceRequest_heldPreparation
#print axioms raisedRequest_heldDemandsKept

end Hilbert16.InversePackets.OperationalLaterTailData
