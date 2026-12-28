import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedHeldItems
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesLeft
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.OwningSymbols.AncestorsAnnounced
import Hilbert16.OwningSymbols.ChildAncestorProjectionCheck
import Hilbert16.OwningSymbols.FiniteRequestHeld
import Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes
import Hilbert16.OwningSymbols.Pending.DisplayedEnteringLabels
import Hilbert16.PacketCalculus.FormalRateTranslation
/-!
# Held demands of a displayed history

Source: 03-separation.tex:132–147,191–205;
04-calculus.tex:141–158,291–313,315–354.
-/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore Tag F n b) (γ : Space m)
  (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
  (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
  {R Q W : PacketRequest m n k b}

private theorem displayedOutputLabels_merge :
    displayedOutputLabels F C γ scaleCoeff
      (displayedMergeRequest F C γ scaleCoeff scaleRep R W) =
        displayedOutputLabels F C γ scaleCoeff R := by
  classical
  let zero := ((zeroPrefixUses m).map fun u => (u.sign, u.label)).toFinset
  let parents : Finset (Bool × PacketLabel m) :=
    (R.transitions.map fun t => (t.sign, ⟨t.band.castSucc, t.prefixValues⟩)).toFinset
  change (R.labels ∪ zero ∪ parents) ∪ zero ∪ parents = R.labels ∪ zero ∪ parents
  apply Finset.ext
  intro x
  simp only [Finset.mem_union]
  tauto

private theorem displayedMerge_bandUse {u : PacketDomainUse m}
    (used : u ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R W).mainBandUses) :
    u ∈ displayedMainUses F C γ scaleCoeff R := by
  classical
  obtain ⟨x, announced, item⟩ := List.mem_flatMap.mp used
  change x ∈ (displayedOutputLabels F C γ scaleCoeff R).toList at announced
  rcases Finset.mem_union.mp (Finset.mem_toList.mp announced) with listedOrZero | parents
  · rcases Finset.mem_union.mp listedOrZero with listed | zero
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, Finset.mem_toList.mpr listed, item⟩)
    · obtain ⟨v, hz, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp zero)
      obtain ⟨sign, _, hsign⟩ := List.mem_flatMap.mp hz
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hsign
      dsimp only at item
      rw [dite_eq_left (show j.castSucc.val < m from j.isLt)] at item
      obtain rfl := List.mem_singleton.mp item
      exact List.mem_append_left _ (List.mem_append_right _ hz)
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp parents)
    dsimp only at item
    rw [dite_eq_left (show t.band.castSucc.val < m from t.band.isLt)] at item
    obtain rfl := List.mem_singleton.mp item
    exact List.mem_append_left _ (parent_mem_baseUses F C γ scaleCoeff R ht)

private theorem displayedMerge_mainUse {u : PacketDomainUse m}
    (used : u ∈ displayedMainUses F C γ scaleCoeff
      (displayedMergeRequest F C γ scaleCoeff scaleRep R W)) :
    u ∈ displayedSourceUses F C γ scaleCoeff R := by
  rcases List.mem_append.mp used with base | band
  · rcases List.mem_append.mp base with prefixOrBackground | zero
    · rcases List.mem_append.mp prefixOrBackground with literalOrParent | background
      · rcases List.mem_append.mp literalOrParent with literal | parent
        · exact literal
        · exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ parent))))
      · exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_right _ background)))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ zero))
  · exact List.mem_append_left _ (displayedMerge_bandUse C γ scaleCoeff scaleRep band)

/-- Replaying the finite lists of the old overlay asks only for already
paid occurrences. The overlay still carries the original transitions. -/
private theorem displayedSourceUses_merge_subset_aux :
    ∀ u ∈ displayedSourceUses F C γ scaleCoeff
      (displayedMergeRequest F C γ scaleCoeff scaleRep R W),
      u ∈ displayedSourceUses F C γ scaleCoeff R := by
  intro u used
  rcases List.mem_append.mp used with main | extra
  · exact displayedMerge_mainUse C γ scaleCoeff scaleRep main
  · rcases List.mem_append.mp extra with factors | terminal
    · rcases List.mem_append.mp factors with label | occurrence
      · obtain ⟨x, listed, read⟩ := List.mem_flatMap.mp label
        have was : x ∈ displayedOutputLabels F C γ scaleCoeff R := by
          rw [← displayedOutputLabels_merge C γ scaleCoeff scaleRep (R := R) (W := W)]
          exact Finset.mem_toList.mp listed
        exact taylorFactorUses_subset_of_label F C γ scaleCoeff scaleRep R was u read
      · obtain ⟨v, asked, read⟩ := List.mem_flatMap.mp occurrence
        by_cases main : v.backgroundNode = none
        · exact taylorFactorUses_subset_of_use F C γ scaleCoeff scaleRep R
            (displayedMerge_mainUse C γ scaleCoeff scaleRep asked) main u read
        · unfold taylorFactorUsesAt at read
          rw [if_neg main] at read
          exact (List.not_mem_nil read).elim
    · exact List.mem_append_right _ (List.mem_append_right _ terminal)

/-- At the actual displayed overlay, every earlier generated transition is
already in the native source. Every new entering factor transition has
its native prefix announced by the old displayed output parent. -/
theorem displayedSourceRequest_heldItemsInNative
    (refines : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines W)
    (held : HeldItemsCovered (displayedMergeRequest F C γ scaleCoeff scaleRep R W) Q) :
    HeldItemsCovered W (displayedSourceRequest F C γ scaleCoeff scaleRep Q) := by
  have oldTransition : ∀ t ∈ (displayedSourceRequest F C γ scaleCoeff scaleRep R).transitions,
      t ∈ W.transitions := refines.2.2.2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j joined x listed touches
    apply refines.1
    change x ∈ displayedSourceLabels F C γ scaleCoeff R
    have old := displayedSourceLabels_of_heldItems C γ scaleCoeff held joined listed touches
    unfold displayedSourceLabels at old ⊢
    rw [displayedOutputLabels_merge C γ scaleCoeff scaleRep (R := R) (W := W)] at old
    exact old
  · intro j joined u used touches
    exact refines.2.2.2.1 u (displayedSourceUses_merge_subset_aux C γ scaleCoeff scaleRep u
      (displayedSourceUses_of_heldItems C γ scaleCoeff held joined used touches))
  · intro j joined r used
    exact held.normalizations j joined r used
  · intro j joined u used touches fresh
    have payOriginal (t : TransitionRequest m) (asked : t ∈ Q.transitions)
        (before : t.band.val ≤ j.val + 1) (new : t ∉ R.transitions) :
        (t.sign, ⟨t.band.castSucc, t.prefixValues⟩) ∈ W.labels :=
      refines.1 (displayedOutputLabels_subset_sourceLabels F C γ scaleCoeff R
        (held.transitions j joined t asked before new))
    rcases List.mem_append.mp used with givenOrDeep | factors
    · rcases List.mem_append.mp givenOrDeep with original | deep
      · exact payOriginal u original touches (fun old =>
          fresh (oldTransition u (List.mem_append_left _ (List.mem_append_left _ old))))
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp deep
        exact payOriginal t ht touches (fun old =>
          fresh (oldTransition _ (List.mem_append_left _ (List.mem_append_right _
            (List.mem_map_of_mem old)))))
    · obtain ⟨t, ht, generated⟩ := List.mem_flatMap.mp factors
      have new : t ∉ R.transitions := fun old =>
        fresh (oldTransition u (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, old, generated⟩)))
      rcases List.mem_cons.mp generated with rfl | factor
      · apply refines.1
        apply displayedOutputLabels_subset_sourceLabels F C γ scaleCoeff R
        apply Finset.mem_union_left
        apply Finset.mem_union_right
        let v : PacketDomainUse m := ⟨t.sign, ⟨t.band.castSucc, 0⟩, none, t.band, .band⟩
        refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨v, ?_, rfl⟩)
        exact List.mem_flatMap.mpr ⟨t.sign, by cases t.sign <;> simp,
          List.mem_map.mpr ⟨t.band, List.mem_finRange t.band, rfl⟩⟩
      · obtain ⟨f, member, rfl⟩ := List.mem_map.mp factor
        apply refines.1
        exact displayedNativeFactorLabel_mem C γ scaleCoeff (held.transitions j joined t ht touches new)
          (Finset.mem_toList.mp member)
  · intro j joined u used before
    apply oldTransition
    rcases List.mem_append.mp used with givenOrDeep | factors
    · apply List.mem_append_left
      rcases List.mem_append.mp givenOrDeep with original | deep
      · exact List.mem_append_left _ (held.earlierTransitions j joined u original before)
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp deep
        exact List.mem_append_right _ (List.mem_map_of_mem
          (held.earlierTransitions j joined t ht before))
    · obtain ⟨t, ht, generated⟩ := List.mem_flatMap.mp factors
      have same : u.band = t.band := by
        rcases List.mem_cons.mp generated with rfl | mapped
        · rfl
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp mapped
          rfl
      exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨t, held.earlierTransitions j joined t ht (same ▸ before), generated⟩)

/-- The merge repeats only uses that the original source already pays. -/
theorem displayedSourceUses_merge_subset (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R W : PacketRequest m n k b) :
    ∀ u ∈ displayedSourceUses F C γ scaleCoeff
      (displayedMergeRequest F C γ scaleCoeff scaleRep R W),
      u ∈ displayedSourceUses F C γ scaleCoeff R :=
  displayedSourceUses_merge_subset_aux C γ scaleCoeff scaleRep

/-- Held items are preserved at the actual displayed source preparation.
The preparation of each new factor at an entering join uses the finite
factor labels of the old output parent. -/
theorem displayedSourceRequest_heldItems (kept : HeldItemsCovered R Q) :
    HeldItemsCovered (displayedSourceRequest F C γ scaleCoeff scaleRep R)
      (displayedSourceRequest F C γ scaleCoeff scaleRep Q) := by
  let W := displayedSourceRequest F C γ scaleCoeff scaleRep R
  have refines : W.Refines W := PacketRequest.refines_refl _
  have merged := displayedMergeRequest_refines_left F C γ scaleCoeff scaleRep R W refines
  have reached : HeldItemsCovered (displayedMergeRequest F C γ scaleCoeff scaleRep R W) Q :=
    Hilbert16.OwningSymbols.heldItemsCovered_refine_left merged rfl kept
  exact displayedSourceRequest_heldItemsInNative C γ scaleCoeff scaleRep refines reached

/-- The displayed source plan lists the fixed zero items of its core.
Source: 04-calculus.tex:141–158,280–304,315–354. -/
theorem displayedSourceRequest_listsFixedZeros (R : PacketRequest m n k b) :
    ListsFixedZeros C (displayedSourceRequest F C γ scaleCoeff scaleRep R) := by
  classical
  have zeroLabel (sign : Bool) (j : Fin m) :
      (sign, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ displayedOutputLabels F C γ scaleCoeff R := by
    refine Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr ?_))
    refine List.mem_map.mpr ⟨⟨sign, ⟨j.castSucc, 0⟩, none, j, .band⟩, ?_, rfl⟩
    exact List.mem_flatMap.mpr ⟨sign, by cases sign <;> simp,
      List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
  refine ⟨?_, fun u fixed => ?_⟩
  · intro x fixed
    obtain ⟨u, listed, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp fixed)
    obtain ⟨sign, _, bands⟩ := List.mem_flatMap.mp listed
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp bands
    exact displayedOutputLabels_subset_sourceLabels F C γ scaleCoeff R (zeroLabel sign j)
  · rcases (mem_fixedZeroUses C u).mp fixed with main | ⟨l, j, sign, rfl⟩ | ⟨l, sign, rfl⟩
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ main))
    · refine taylorFactorUses_subset_of_label F C γ scaleCoeff scaleRep R (zeroLabel sign j) _ ?_
      unfold taylorFactorUses
      rw [dite_eq_left (show j.castSucc.val < m from j.isLt)]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨l, List.mem_finRange l, rfl⟩)
    · refine List.mem_append_right _ (List.mem_append_right _ ?_)
      exact List.mem_flatMap.mpr ⟨l, List.mem_finRange l,
        List.mem_map.mpr ⟨sign, by cases sign <;> simp, rfl⟩⟩

/-- The source plan of the displayed overlay asks only for items of the native request. -/
private theorem displayedSourceRequest_merge_items
    (refines : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines W) :
    let source := displayedSourceRequest F C γ scaleCoeff scaleRep
      (displayedMergeRequest F C γ scaleCoeff scaleRep R W)
    source.labels ⊆ W.labels ∧ (∀ u ∈ source.domainUses, u ∈ W.domainUses) ∧
      ∀ t ∈ source.transitions, t ∈ W.transitions := by
  refine ⟨?_, fun u used => refines.2.2.2.1 u
    (displayedSourceUses_merge_subset_aux C γ scaleCoeff scaleRep u used),
    refines.2.2.2.2.2.2.1⟩
  intro x listed
  apply refines.1
  change x ∈ displayedSourceLabels F C γ scaleCoeff R
  change x ∈ displayedSourceLabels F C γ scaleCoeff
    (displayedMergeRequest F C γ scaleCoeff scaleRep R W) at listed
  unfold displayedSourceLabels at listed ⊢
  rwa [displayedOutputLabels_merge C γ scaleCoeff scaleRep (R := R) (W := W)] at listed

/-- The native request behind a displayed overlay pays the items and the entering prefixes of the
source plan of a later request. Source: 03-separation.tex:132–147,191–205;
04-calculus.tex:141–158,291–313,315–354. -/
theorem displayedSourceRequest_heldPreparationInNative
    (refines : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines W)
    (items : HeldItemsCovered (displayedMergeRequest F C γ scaleCoeff scaleRep R W) Q)
    (entries : HeldEntryPrefixes (displayedMergeRequest F C γ scaleCoeff scaleRep R W) Q) :
    HeldPreparationItems W (displayedSourceRequest F C γ scaleCoeff scaleRep Q) := by
  refine ⟨displayedSourceRequest_heldItemsInNative C γ scaleCoeff scaleRep refines items, ?_⟩
  obtain ⟨labels, uses, transitions⟩ :=
    displayedSourceRequest_merge_items C γ scaleCoeff scaleRep refines
  have zeros := (displayedSourceRequest_listsFixedZeros C γ scaleCoeff scaleRep R).mono refines
  have allLabels := Finset.union_subset labels zeros.1
  intro j joined
  obtain ⟨labelEntries, useEntries, transitionEntries⟩ :=
    Hilbert16.ExponentialMonomial.displayedSourceRequest_keepsOwnedEntryPrefixesAt C γ scaleCoeff
      scaleRep (L := displayedMergeRequest F C γ scaleCoeff scaleRep R W) joined items
      (entries j joined)
  refine ⟨?_, ?_, ?_⟩
  · intro x listed fresh deeper
    exact allLabels (labelEntries x listed (fun old => fresh (allLabels old)) deeper)
  · intro u used fresh owned later
    refine (useEntries u used (fun old => fresh ?_) owned later).imp id (fun old => allLabels old)
    exact (List.mem_append.mp old).elim (uses u) (zeros.2 u)
  · intro t asked fresh deeper
    exact allLabels (transitionEntries t asked (fun old => fresh (transitions t old)) deeper)

/-- The native request behind a displayed overlay pays the whole guard of the source plan of a later
request. Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:141–158,291–313,315–354. -/
theorem displayedSourceRequest_heldInNative
    (refines : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines W)
    (held : HeldDemandsKept (displayedMergeRequest F C γ scaleCoeff scaleRep R W) Q) :
    HeldDemandsKept W (displayedSourceRequest F C γ scaleCoeff scaleRep Q) :=
  have paid := displayedSourceRequest_heldPreparationInNative C γ scaleCoeff scaleRep refines
    held.items held.entries
  ⟨fun joined => (held.words joined).trans refines.2.2.1, paid.1, paid.2⟩

/-- The displayed preparation keeps the held items and the entering prefixes.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:141–158,280–304,315–354. -/
theorem displayedSourceRequest_keepsHeld :
    PreparationKeepsHeld C (displayedSourceRequest F C γ scaleCoeff scaleRep) := by
  intro L R _ kept
  have refines := PacketRequest.refines_refl (displayedSourceRequest F C γ scaleCoeff scaleRep L)
  have merged := displayedMergeRequest_refines_left F C γ scaleCoeff scaleRep L _ refines
  have paid : HeldPreparationItems (displayedMergeRequest F C γ scaleCoeff scaleRep L
      (displayedSourceRequest F C γ scaleCoeff scaleRep L)) R :=
    HeldPreparationItems.monoEarlier ⟨kept.items, kept.entries⟩ merged Finset.Subset.rfl
  exact displayedSourceRequest_heldPreparationInNative C γ scaleCoeff scaleRep refines paid.1 paid.2

#print axioms displayedSourceRequest_listsFixedZeros
#print axioms displayedSourceRequest_heldInNative
#print axioms displayedSourceRequest_keepsHeld
#print axioms displayedSourceRequest_heldItems
#print axioms displayedSourceUses_merge_subset
#print axioms displayedSourceRequest_heldItemsInNative

end Hilbert16.ExponentialMonomial
