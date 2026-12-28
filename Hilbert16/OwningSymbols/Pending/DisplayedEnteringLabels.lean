import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedHeldItems
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.OwningSymbols.AncestorsAnnounced
import Hilbert16.OwningSymbols.ChildAncestorProjectionCheck
import Hilbert16.OwningSymbols.Pending.ArithmeticOwnedEntryPrefixes
import Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes
import Hilbert16.OwningSymbols.Pending.BandParentEntries
import Hilbert16.OwningSymbols.Pending.TaylorFactorPrefixes
import Hilbert16.OwningSymbols.WordsItemsKept
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Entering labels of the displayed source

Source: 03-separation.tex:132–147 and 04-calculus.tex:141–158,280–304,315–354.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols
open private termFactors_displayedTerms_eq from Hilbert16.OwningSymbols.Pending.TaylorFactorPrefixes
open private labelAtDepth_congr from Hilbert16.OwningSymbols.Pending.BandParentEntries
open private childEntry_eq_parentEntry from Hilbert16.OwningSymbols.Pending.ArithmeticOwnedEntryPrefixes

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore Tag F n b) (γ : Space m)
  (scale : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
  (scaleRep : ∀ sign j l, OrdinaryCoefficient n b (scale sign j l))
  {L R : PacketRequest m n k b} {j : Fin m}

private theorem fixedZeroLabel_mem (sign : Bool) (i : Fin m) :
    (sign, (⟨i.castSucc, 0⟩ : PacketLabel m)) ∈ fixedZeroLabels m := by
  classical
  have both : sign ∈ [true, false] := by cases sign <;> simp
  have main : (⟨sign, ⟨i.castSucc, 0⟩, none, i, .band⟩ : PacketDomainUse m) ∈ fixedZeroMainUses m :=
    List.mem_flatMap.mpr ⟨sign, both, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩
  exact List.mem_toFinset.mpr (List.mem_map_of_mem main)

private theorem displayedOutputLabel_entry (input : OwnedEntryPrefixesAt j L R)
    {x : Bool × PacketLabel m} (used : x ∈ displayedOutputLabels F C γ scale R)
    (fresh : x ∉ displayedOutputLabels F C γ scale L) (deeper : j.val + 1 < x.2.1.val) :
    (x.1, enteringPrefix j x.2 deeper) ∈ displayedOutputLabels F C γ scale L := by
  classical
  rcases Finset.mem_union.mp used with listedOrZero | parents
  · rcases Finset.mem_union.mp listedOrZero with listed | zero
    · have old := input.1 x listed (fun h => fresh (Finset.mem_union_left _ (Finset.mem_union_left _ h))) deeper
      exact Finset.mem_union_left _ (Finset.mem_union_left _ old)
    · exact (fresh (Finset.mem_union_left _ (Finset.mem_union_right _ zero))).elim
  · obtain ⟨t, transition, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp parents)
    have old := input.2.2 t transition (fun h =>
      fresh (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem h)))) deeper
    exact Finset.mem_union_left _ (Finset.mem_union_left _ old)

private theorem displayedFactor_entry {i q : Fin m} {sign : Bool} (x : Space q.val)
    (before : i.val ≤ q.val)
    (parent : (sign, (⟨i.castSucc, x ∘ Fin.castLE before⟩ : PacketLabel m)) ∈ displayedOutputLabels F C γ scale L)
    {f : Fin m × Space q.val} (factor : f ∈ termFactors (displayedTerms C γ sign q x)) :
    (sign, ⟨i.castSucc, f.2 ∘ Fin.castLE before⟩) ∈ (withZeros C (displayedSourceRequest F C γ scale scaleRep L)).labels := by
  classical
  rcases displayedTerms_factor_restrict C γ sign x before factor with fixed | native
  · rw [fixed]
    exact Finset.mem_union_right _ (fixedZeroLabel_mem sign i)
  · exact Finset.mem_union_left _ (displayedNativeFactorLabel_mem C γ scale parent native)

set_option maxHeartbeats 600000 in
/-- A new deeper displayed source label has its entering prefix among
the previously prepared labels or the fixed zero labels of the core. -/
theorem displayedSourceLabels_keepsEnteringPrefixes (input : OwnedEntryPrefixesAt j L R)
    {x : Bool × PacketLabel m} (used : x ∈ (displayedSourceRequest F C γ scale scaleRep R).labels)
    (fresh : x ∉ (withZeros C (displayedSourceRequest F C γ scale scaleRep L)).labels)
    (deeper : j.val + 1 < x.2.1.val) :
    (x.1, enteringPrefix j x.2 deeper) ∈ (withZeros C (displayedSourceRequest F C γ scale scaleRep L)).labels := by
  classical
  rcases Finset.mem_union.mp used with output | native
  · have newOutput : x ∉ displayedOutputLabels F C γ scale L := fun old =>
      fresh (Finset.mem_union_left _ (displayedOutputLabels_subset_sourceLabels F C γ scale L old))
    have old := displayedOutputLabel_entry C γ scale input output newOutput deeper
    exact Finset.mem_union_left _ (displayedOutputLabels_subset_sourceLabels F C γ scale L old)
  · obtain ⟨y, output, factor⟩ := Finset.mem_biUnion.mp native
    have newOutput : y ∉ displayedOutputLabels F C γ scale L := fun old =>
      fresh (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, old, factor⟩)))
    unfold displayedNativeFactorLabels at factor
    split_ifs at factor with nonterminal
    · obtain ⟨f, member, rfl⟩ := Finset.mem_image.mp factor
      let cut : Fin m := ⟨j.val + 1, deeper.trans nonterminal⟩
      let band : Fin m := ⟨y.2.1.val, nonterminal⟩
      have earlier : cut.val ≤ band.val := deeper.le
      have paid : (y.1, (⟨cut.castSucc, y.2.2 ∘ Fin.castLE earlier⟩ : PacketLabel m)) ∈
          displayedOutputLabels F C γ scale L :=
        displayedOutputLabel_entry C γ scale input output newOutput deeper
      change (y.1, (⟨cut.castSucc, f.2 ∘ Fin.castLE earlier⟩ : PacketLabel m)) ∈ _
      exact displayedFactor_entry C γ scale scaleRep (L := L) (i := cut) (q := band) y.2.2 earlier paid member
    · exact (Finset.notMem_empty _ factor).elim

private theorem displayedMainUse_entry (joined : j ∈ L.retainedJoins) (kept : HeldItemsCovered L R)
    (input : OwnedEntryPrefixesAt j L R) {u : PacketDomainUse m}
    (used : u ∈ displayedMainUses F C γ scale R) (fresh : u ∉ displayedMainUses F C γ scale L)
    (main : u.backgroundNode = none) (owned : u.Owned) (later : j < u.owner) :
    let entryLabel := labelAtDepth u.label (min u.label.1.val (j.val + 1)) (min_le_left _ _)
    entryLabel.2 = 0 ∨ (u.sign, entryLabel) ∈ displayedOutputLabels F C γ scale L := by
  classical
  have listed {x : Bool × PacketLabel m} (mem : x ∈ L.labels) : x ∈ displayedOutputLabels F C γ scale L :=
    Finset.mem_union_left _ (Finset.mem_union_left _ mem)
  rcases List.mem_append.mp used with base | band
  · rcases List.mem_append.mp base with prefixOrBackground | zero
    · rcases List.mem_append.mp prefixOrBackground with prefixUses | bg
      · rcases List.mem_append.mp prefixUses with explicit | transitions
        · have newInput : u ∉ L.domainUses := fun old =>
            fresh (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ old))))
          exact (input.2.1 u explicit newInput owned later).imp id listed
        · obtain ⟨t, transition, member⟩ := List.mem_flatMap.mp transitions
          have newInput : t ∉ L.transitions := fun old =>
            fresh (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, old, member⟩)))))
          rcases List.mem_cons.mp member with rfl | child
          · right
            have depth : j.val + 1 ≤ t.band.val := Nat.succ_le_of_lt (Fin.lt_def.mp later)
            let parentLabel : PacketLabel m := ⟨t.band.castSucc, t.prefixValues⟩
            change (t.sign, labelAtDepth parentLabel (min t.band.val (j.val + 1)) _) ∈ _
            rw [labelAtDepth_congr parentLabel (min_eq_right depth) (he := depth)]
            exact listed (transitionEntry_mem_of_ownedEntryPrefixes joined kept input transition newInput later)
          · obtain ⟨a, _, rfl⟩ := List.mem_map.mp child
            right
            rw [childEntry_eq_parentEntry t a later]
            exact listed (transitionEntry_mem_of_ownedEntryPrefixes joined kept input transition newInput later)
      · obtain ⟨t, _, member⟩ := List.mem_flatMap.mp bg
        rcases List.mem_append.mp member with zero | factor
        · obtain ⟨l, _, child⟩ := List.mem_flatMap.mp zero
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp child
          cases main
        · obtain ⟨f, _, child⟩ := List.mem_flatMap.mp factor
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp child
          cases main
    · exact (fresh (List.mem_append_left _ (List.mem_append_right _ zero))).elim
  · obtain ⟨x, selected, item⟩ := List.mem_flatMap.mp band
    have newInput : x ∉ L.labels := fun old =>
      fresh (List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, Finset.mem_toList.mpr old, item⟩))
    split_ifs at item with nonterminal
    · obtain rfl := List.mem_singleton.mp item
      have depth := Nat.succ_le_of_lt (Fin.lt_def.mp later)
      obtain same | deeper := eq_or_lt_of_le depth
      · exact (newInput (kept.labels j joined x (Finset.mem_toList.mp selected) (Or.inl same.ge))).elim
      · right
        rw [labelAtDepth_congr _ (min_eq_right depth) (he := depth)]
        exact listed (input.1 x (Finset.mem_toList.mp selected) newInput deeper)
    · exact (List.not_mem_nil item).elim

theorem displayedSourceTransitions_keepsEnteringPrefixes (input : OwnedEntryPrefixesAt j L R)
    {t : TransitionRequest m} (used : t ∈ (displayedSourceRequest F C γ scale scaleRep R).transitions)
    (fresh : t ∉ (withZeros C (displayedSourceRequest F C γ scale scaleRep L)).transitions)
    (deeper : j.val + 1 < t.band.val) :
    (t.sign, enteringPrefix j ⟨t.band.castSucc, t.prefixValues⟩ deeper) ∈
      (withZeros C (displayedSourceRequest F C γ scale scaleRep L)).labels := by
  classical
  have listed {x : Bool × PacketLabel m} (mem : x ∈ L.labels) :
      x ∈ (withZeros C (displayedSourceRequest F C γ scale scaleRep L)).labels :=
    Finset.mem_union_left _ (displayedOutputLabels_subset_sourceLabels F C γ scale L
      (Finset.mem_union_left _ (Finset.mem_union_left _ mem)))
  rcases List.mem_append.mp used with output | factors
  · rcases List.mem_append.mp output with given | shifted
    · have newInput : t ∉ L.transitions := fun old => fresh (List.mem_append_left _ (List.mem_append_left _ old))
      exact listed (input.2.2 t given newInput deeper)
    · obtain ⟨original, given, rfl⟩ := List.mem_map.mp shifted
      have newInput : original ∉ L.transitions := fun old =>
        fresh (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem old)))
      exact listed (input.2.2 original given newInput deeper)
  · obtain ⟨original, given, inFactors⟩ := List.mem_flatMap.mp factors
    have newInput : original ∉ L.transitions := fun old =>
      fresh (List.mem_append_right _ (List.mem_flatMap.mpr ⟨original, old, inFactors⟩))
    rcases List.mem_cons.mp inFactors with rfl | factor
    · let cut : Fin m := ⟨j.val + 1, deeper.trans original.band.isLt⟩
      exact Finset.mem_union_right _ (fixedZeroLabel_mem original.sign cut)
    · obtain ⟨f, member, rfl⟩ := List.mem_map.mp factor
      let cut : Fin m := ⟨j.val + 1, deeper.trans original.band.isLt⟩
      have paid := input.2.2 original given newInput deeper
      have announced : (original.sign, ⟨cut.castSucc, original.prefixValues ∘ Fin.castLE deeper.le⟩) ∈
          displayedOutputLabels F C γ scale L :=
        Finset.mem_union_left _ (Finset.mem_union_left _ paid)
      exact displayedFactor_entry C γ scale scaleRep (i := cut) original.prefixValues deeper.le
        announced (Finset.mem_toList.mp member)

private theorem displayedSourceTransition_entry (joined : j ∈ L.retainedJoins)
    (kept : HeldItemsCovered L R) (input : OwnedEntryPrefixesAt j L R) {t : TransitionRequest m}
    (used : t ∈ displayedSourceTransitions C γ R) (fresh : t ∉ displayedSourceTransitions C γ L)
    (later : j < t.band) :
    (t.sign, labelAtDepth ⟨t.band.castSucc, t.prefixValues⟩ (j.val + 1)
      (Nat.succ_le_of_lt (Fin.lt_def.mp later))) ∈ displayedOutputLabels F C γ scale L := by
  classical
  apply Finset.mem_union_left
  apply Finset.mem_union_left
  rcases List.mem_append.mp used with original | deep
  · exact transitionEntry_mem_of_ownedEntryPrefixes joined kept input original
      (fun old => fresh (List.mem_append_left _ old)) later
  · obtain ⟨original, listed, rfl⟩ := List.mem_map.mp deep
    exact transitionEntry_mem_of_ownedEntryPrefixes joined kept input listed
      (fun old => fresh (List.mem_append_right _ (List.mem_map_of_mem old))) later

private theorem taylorFactorUse_depth {x : Bool × PacketLabel m} {u : PacketDomainUse m}
    (used : u ∈ taylorFactorUses C γ x) : u.label.1.val = x.2.1.val := by
  unfold taylorFactorUses at used
  split_ifs at used
  · rcases List.mem_append.mp used with factor | zero
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp factor
      rfl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp zero
      rfl
  · exact (List.not_mem_nil used).elim

set_option maxHeartbeats 600000 in
private theorem taylorFactorUse_entry {r : Fin m} {x : Bool × PacketLabel m}
    {u : PacketDomainUse m} (used : u ∈ taylorFactorUses C γ x)
    (sourceDepth : r.val ≤ x.2.1.val) (depth : r.val ≤ u.label.1.val)
    (paid : (x.1, labelAtDepth x.2 r.val sourceDepth) ∈ displayedOutputLabels F C γ scale L) :
    (labelAtDepth u.label r.val depth).2 = 0 ∨
      (u.sign, labelAtDepth u.label r.val depth) ∈
        (withZeros C (displayedSourceRequest F C γ scale scaleRep L)).labels := by
  unfold taylorFactorUses at used
  split_ifs at used with nonterminal
  · rcases List.mem_append.mp used with factor | zero
    · obtain ⟨f, member, rfl⟩ := List.mem_map.mp factor
      right
      let band : Fin m := ⟨x.2.1.val, nonterminal⟩
      have actual : f ∈ termFactors (displayedTerms C γ x.1 band x.2.2) := by
        rw [termFactors_displayedTerms_eq]
        exact Finset.mem_toList.mp member
      exact displayedFactor_entry C γ scale scaleRep (L := L) (i := r) (q := band)
        x.2.2 sourceDepth paid actual
    · obtain ⟨l, _, rfl⟩ := List.mem_map.mp zero
      exact Or.inl rfl
  · exact (List.not_mem_nil used).elim

private theorem enteringDepth_le {u : PacketDomainUse m} (owned : u.Owned) (later : j < u.owner) :
    j.val + 1 ≤ u.label.1.val := by
  have leOwner := Nat.succ_le_of_lt (Fin.lt_def.mp later)
  rcases owned with band | ⟨fringe, _⟩ | leaf
  · exact band ▸ leOwner
  · exact fringe ▸ leOwner.trans (Nat.le_succ _)
  · exact (leOwner.trans u.owner.isLt.le).trans_eq leaf.symm

set_option maxHeartbeats 600000 in
/-- The displayed preparation preserves the entering prefixes of actual
owned occurrences, including the Taylor factors read on their regions. -/
theorem displayedSourceUses_keepsEnteringPrefixes (joined : j ∈ L.retainedJoins)
    (kept : HeldItemsCovered L R) (input : OwnedEntryPrefixesAt j L R)
    {u : PacketDomainUse m} (used : u ∈ displayedSourceUses F C γ scale R)
    (fresh : u ∉ displayedSourceUses F C γ scale L) (owned : u.Owned) (later : j < u.owner) :
    let entryLabel := labelAtDepth u.label (min u.label.1.val (j.val + 1)) (min_le_left _ _)
    entryLabel.2 = 0 ∨
      (u.sign, entryLabel) ∈ (withZeros C (displayedSourceRequest F C γ scale scaleRep L)).labels := by
  classical
  let r : Fin m := ⟨j.val + 1, (Nat.succ_le_of_lt (Fin.lt_def.mp later)).trans_lt u.owner.isLt⟩
  have listed {x : Bool × PacketLabel m} (mem : x ∈ displayedOutputLabels F C γ scale L) :
      x ∈ (withZeros C (displayedSourceRequest F C γ scale scaleRep L)).labels :=
    Finset.mem_union_left _ (displayedOutputLabels_subset_sourceLabels F C γ scale L mem)
  rcases List.mem_append.mp used with direct | added
  · have newDirect : u ∉ displayedMainUses F C γ scale L := fun old => fresh (List.mem_append_left _ old)
    by_cases main : u.backgroundNode = none
    · exact (displayedMainUse_entry C γ scale joined kept input direct newDirect main owned later).imp id listed
    · rcases List.mem_append.mp direct with base | band
      · rcases List.mem_append.mp base with prefixOrBackground | zero
        · rcases List.mem_append.mp prefixOrBackground with prefixUses | bg
          · rcases List.mem_append.mp prefixUses with explicit | transition
            · have newInput : u ∉ L.domainUses := fun old =>
                newDirect (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_left _ (List.mem_append_left _ old))))
              exact (input.2.1 u explicit newInput owned later).imp id (fun old =>
                listed (Finset.mem_union_left _ (Finset.mem_union_left _ old)))
            · obtain ⟨t, _, member⟩ := List.mem_flatMap.mp transition
              rcases List.mem_cons.mp member with rfl | child
              · exact (main rfl).elim
              · obtain ⟨a, _, rfl⟩ := List.mem_map.mp child
                exact (main rfl).elim
          · obtain ⟨t, transition, member⟩ := List.mem_flatMap.mp bg
            have novel : t ∉ displayedSourceTransitions C γ L := fun old =>
              newDirect (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
                (List.mem_flatMap.mpr ⟨t, old, member⟩))))
            rcases List.mem_append.mp member with zero | factor
            · obtain ⟨l, _, read⟩ := List.mem_flatMap.mp zero
              obtain ⟨a, _, rfl⟩ := List.mem_map.mp read
              left
              rw [childEntry_eq_parentEntry { t with prefixValues := 0 } a later]
              rfl
            · obtain ⟨f, factorListed, read⟩ := List.mem_flatMap.mp factor
              obtain ⟨a, _, rfl⟩ := List.mem_map.mp read
              right
              have depth := Nat.succ_le_of_lt (Fin.lt_def.mp later)
              have paid := displayedSourceTransition_entry C γ scale joined kept input transition novel later
              rw [childEntry_eq_parentEntry { t with prefixValues := f.2 } a later]
              exact displayedFactor_entry C γ scale scaleRep (L := L)
                (i := ⟨j.val + 1, depth.trans_lt t.band.isLt⟩) (q := t.band)
                t.prefixValues depth paid (Finset.mem_toList.mp factorListed)
        · exact (newDirect (List.mem_append_left _ (List.mem_append_right _ zero))).elim
      · obtain ⟨x, _, member⟩ := List.mem_flatMap.mp band
        split_ifs at member
        · obtain rfl := List.mem_singleton.mp member
          exact (main rfl).elim
        · exact (List.not_mem_nil member).elim
  · rcases List.mem_append.mp added with factors | terminal
    · rcases List.mem_append.mp factors with label | occurrence
      · obtain ⟨x, selected, member⟩ := List.mem_flatMap.mp label
        have newOutput : x ∉ displayedOutputLabels F C γ scale L := fun old =>
          fresh (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨x, Finset.mem_toList.mpr old, member⟩))))
        have same := taylorFactorUse_depth C γ member
        have depth := enteringDepth_le owned later
        have sourceDepth : r.val ≤ x.2.1.val := same ▸ depth
        have deeper : r.val < x.2.1.val := by
          refine lt_of_le_of_ne sourceDepth (fun equal => newOutput ?_)
          exact displayedOutputLabels_of_heldItems C γ scale kept joined (Finset.mem_toList.mp selected)
            (Or.inl equal.ge)
        have paid := displayedOutputLabel_entry C γ scale input (Finset.mem_toList.mp selected) newOutput deeper
        rw [labelAtDepth_congr _ (min_eq_right depth) (he := depth)]
        exact taylorFactorUse_entry C γ scale scaleRep member sourceDepth depth paid
      · obtain ⟨v, selected, member⟩ := List.mem_flatMap.mp occurrence
        have freshUse : v ∉ displayedMainUses F C γ scale L := fun old =>
          fresh (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨v, old, member⟩))))
        unfold taylorFactorUsesAt at member
        split_ifs at member with main
        · obtain ⟨w, read, rfl⟩ := List.mem_map.mp member
          have same := taylorFactorUse_depth C γ read
          have depth := enteringDepth_le owned later
          have sourceDepth : r.val ≤ v.label.1.val := same ▸ depth
          have originalOwned : v.Owned := by
            unfold PacketDomainUse.Owned at owned ⊢
            exact same ▸ owned
          have announced := displayedMainUse_entry C γ scale joined kept input selected freshUse main originalOwned later
          rw [labelAtDepth_congr _ (min_eq_right sourceDepth) (he := sourceDepth)] at announced
          have paid : (v.sign, labelAtDepth v.label r.val sourceDepth) ∈ displayedOutputLabels F C γ scale L := by
            rcases announced with zero | listed
            · change (v.sign, (⟨r.castSucc, (labelAtDepth v.label r.val sourceDepth).2⟩ : PacketLabel m)) ∈
                displayedOutputLabels F C γ scale L
              rw [zero]
              exact Finset.mem_union_left _ (Finset.mem_union_right _ (fixedZeroLabel_mem v.sign r))
            · exact listed
          rw [labelAtDepth_congr _ (min_eq_right depth) (he := depth)]
          exact taylorFactorUse_entry C γ scale scaleRep read sourceDepth depth paid
        · exact (List.not_mem_nil member).elim
    · exact (fresh (List.mem_append_right _ (List.mem_append_right _ terminal))).elim

/-- The actual displayed source preparation preserves all three entering
prefix clauses against the old preparation with its fixed zero items. -/
theorem displayedSourceRequest_keepsOwnedEntryPrefixesAt (joined : j ∈ L.retainedJoins)
    (kept : HeldItemsCovered L R) (input : OwnedEntryPrefixesAt j L R) :
    OwnedEntryPrefixesAt j (withZeros C (displayedSourceRequest F C γ scale scaleRep L))
      (displayedSourceRequest F C γ scale scaleRep R) := by
  refine ⟨?_, ?_, ?_⟩
  · intro l used fresh deeper
    exact displayedSourceLabels_keepsEnteringPrefixes C γ scale scaleRep input used fresh deeper
  · intro u used fresh owned later
    exact displayedSourceUses_keepsEnteringPrefixes C γ scale scaleRep joined kept input used
      (fun old => fresh (List.mem_append_left _ old)) owned later
  · intro t used fresh deeper
    exact displayedSourceTransitions_keepsEnteringPrefixes C γ scale scaleRep input used fresh deeper

#print axioms displayedSourceLabels_keepsEnteringPrefixes
#print axioms displayedSourceTransitions_keepsEnteringPrefixes
#print axioms displayedSourceUses_keepsEnteringPrefixes
#print axioms displayedSourceRequest_keepsOwnedEntryPrefixesAt

end Hilbert16.ExponentialMonomial
