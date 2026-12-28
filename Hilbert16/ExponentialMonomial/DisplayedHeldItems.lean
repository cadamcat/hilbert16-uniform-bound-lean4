import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.FormalRateTranslation
set_option autoImplicit false

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore Tag F n b) (γ : Space m)
  (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
  {R Q : PacketRequest m n k b}

private theorem owner_le_entering {j : Fin m} {u : PacketDomainUse m}
    (touch : u.owner ≤ j ∨ (u.owner.val = j.val + 1 ∧ u.region = .band)) :
    u.owner.val ≤ j.val + 1 := by
  rcases touch with earlier | ⟨entry, _⟩
  · exact (Fin.le_iff_val_le_val.mp earlier).trans (Nat.le_succ _)
  · exact entry.le

private theorem parent_mainBandUse (t : TransitionRequest m)
    (announced : (t.sign, ⟨t.band.castSucc, t.prefixValues⟩) ∈ R.labels) :
    sourceParentUse t ∈ R.mainBandUses := by
  refine List.mem_flatMap.mpr ⟨_, Finset.mem_toList.mpr announced, ?_⟩
  have below : t.band.castSucc.val < m := t.band.isLt
  rw [dite_eq_left below]
  exact List.mem_singleton_self _

/-- At a held join, a displayed source label comes from an already listed
label, a fixed zero prefix or an already announced transition parent. -/
theorem displayedOutputLabels_of_heldItems (kept : HeldItemsCovered R Q)
    {j : Fin m} (held : j ∈ R.retainedJoins) {x : Bool × PacketLabel m}
    (used : x ∈ displayedOutputLabels F C γ scaleCoeff Q)
    (touch : x.2.1.val ≤ j.val + 1 ∨ x.2.1.val = m) :
    x ∈ displayedOutputLabels F C γ scaleCoeff R := by
  classical
  rcases Finset.mem_union.mp used with listedOrZero | parents
  · apply Finset.mem_union_left
    rcases Finset.mem_union.mp listedOrZero with listed | zero
    · exact Finset.mem_union_left _ (kept.labels j held x listed touch)
    · exact Finset.mem_union_right _ zero
  · obtain ⟨t, transition, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp parents)
    by_cases old : t ∈ R.transitions
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem old))
    · have before : t.band.val ≤ j.val + 1 :=
        touch.resolve_right (Nat.ne_of_lt t.band.isLt)
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (kept.transitions j held t transition before old))

private theorem backgroundTransitionUses_owner_fringe {t : TransitionRequest m} {u : PacketDomainUse m}
    (used : u ∈ backgroundTransitionUses C γ t) : u.owner = t.band ∧ u.region = .fringe := by
  unfold backgroundTransitionUses at used
  rcases List.mem_append.mp used with zero | factor
  · obtain ⟨l, _, child⟩ := List.mem_flatMap.mp zero
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp child
    exact ⟨rfl, rfl⟩
  · obtain ⟨f, _, child⟩ := List.mem_flatMap.mp factor
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp child
    exact ⟨rfl, rfl⟩

private theorem displayedSourceTransitions_kept (kept : HeldItemsCovered R Q)
    {j : Fin m} (held : j ∈ R.retainedJoins) {t : TransitionRequest m}
    (used : t ∈ displayedSourceTransitions C γ Q) (before : t.band ≤ j) :
    t ∈ displayedSourceTransitions C γ R := by
  rcases List.mem_append.mp used with original | deep
  · exact List.mem_append_left _ (kept.earlierTransitions j held t original before)
  · obtain ⟨original, listed, rfl⟩ := List.mem_map.mp deep
    exact List.mem_append_right _ (List.mem_map_of_mem
      (kept.earlierTransitions j held original listed before))

private theorem displayedMainUses_kept (kept : HeldItemsCovered R Q)
    {j : Fin m} (held : j ∈ R.retainedJoins) {u : PacketDomainUse m}
    (used : u ∈ displayedMainUses F C γ scaleCoeff Q)
    (touch : u.owner ≤ j ∨ (u.owner.val = j.val + 1 ∧ u.region = .band)) :
    u ∈ displayedMainUses F C γ scaleCoeff R := by
  classical
  have originalTransition
      (t : TransitionRequest m) (old : t ∈ R.transitions) (member : u ∈ transitionUses F C γ scaleCoeff t) :
      u ∈ displayedMainUses F C γ scaleCoeff R :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, old, member⟩))))
  rcases List.mem_append.mp used with base | band
  · rcases List.mem_append.mp base with prefixOrBackground | zero
    · rcases List.mem_append.mp prefixOrBackground with mainPrefix | bg
      · rcases List.mem_append.mp mainPrefix with explicit | main
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (kept.uses j held u explicit touch))))
        · obtain ⟨t, transition, member⟩ := List.mem_flatMap.mp main
          by_cases old : t ∈ R.transitions
          · exact originalTransition t old member
          · rcases List.mem_cons.mp member with parent | children
            · have same : u = sourceParentUse t := parent
              subst u
              have label := kept.transitions j held t transition (owner_le_entering touch) old
              exact List.mem_append_right _ (parent_mainBandUse t label)
            · obtain ⟨a, _, rfl⟩ := List.mem_map.mp children
              have before : t.band ≤ j := touch.resolve_right (fun h => by cases h.2)
              exact (old (kept.earlierTransitions j held t transition before)).elim
      · obtain ⟨t, used, member⟩ := List.mem_flatMap.mp bg
        obtain ⟨owner, fringe⟩ := backgroundTransitionUses_owner_fringe C γ member
        rw [owner, fringe] at touch
        have before : t.band ≤ j := touch.resolve_right (fun h => by cases h.2)
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨t, displayedSourceTransitions_kept C γ kept held used before, member⟩)))
    · exact List.mem_append_left _ (List.mem_append_right _ zero)
  · obtain ⟨x, announced, member⟩ := List.mem_flatMap.mp band
    have same : u.owner.val = x.2.1.val := by
      split_ifs at member
      · obtain rfl := List.mem_singleton.mp member
        rfl
      · exact (List.not_mem_nil member).elim
    have old := kept.labels j held x (Finset.mem_toList.mp announced)
      (Or.inl (same ▸ owner_le_entering touch))
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, Finset.mem_toList.mpr old, member⟩)

private theorem taylorFactorUses_owner_depth {x : Bool × PacketLabel m} {u : PacketDomainUse m}
    (used : u ∈ taylorFactorUses C γ x) : u.owner.val = x.2.1.val := by
  unfold taylorFactorUses at used
  split_ifs at used
  · rcases List.mem_append.mp used with factor | zero
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp factor
      rfl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp zero
      rfl
  · exact (List.not_mem_nil used).elim

/-- Every evaluated use at a held join is paid by the earlier displayed
preparation, including each factor at its actual occurrence. -/
theorem displayedSourceUses_of_heldItems (kept : HeldItemsCovered R Q)
    {j : Fin m} (held : j ∈ R.retainedJoins) {u : PacketDomainUse m}
    (used : u ∈ displayedSourceUses F C γ scaleCoeff Q)
    (touch : u.owner ≤ j ∨ (u.owner.val = j.val + 1 ∧ u.region = .band)) :
    u ∈ displayedSourceUses F C γ scaleCoeff R := by
  rcases List.mem_append.mp used with main | extra
  · exact List.mem_append_left _ (displayedMainUses_kept C γ scaleCoeff kept held main touch)
  · apply List.mem_append_right
    rcases List.mem_append.mp extra with factors | terminal
    · apply List.mem_append_left
      rcases List.mem_append.mp factors with label | occurrence
      · obtain ⟨x, listed, read⟩ := List.mem_flatMap.mp label
        have depth := taylorFactorUses_owner_depth C γ read
        have old := displayedOutputLabels_of_heldItems C γ scaleCoeff kept held (Finset.mem_toList.mp listed)
          (Or.inl (depth ▸ owner_le_entering touch))
        exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨x, Finset.mem_toList.mpr old, read⟩)
      · obtain ⟨v, mem, read⟩ := List.mem_flatMap.mp occurrence
        obtain ⟨owner, region, _⟩ := taylorFactorUsesAt_sameOwner C γ v read
        rw [owner, region] at touch
        exact List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨v, displayedMainUses_kept C γ scaleCoeff kept held mem touch, read⟩)
    · exact List.mem_append_right _ terminal

/-- Every new prepared label at a held join would have to come from a new
displayed label at the same band. -/
theorem displayedSourceLabels_of_heldItems (kept : HeldItemsCovered R Q)
    {j : Fin m} (held : j ∈ R.retainedJoins) {y : Bool × PacketLabel m}
    (used : y ∈ displayedSourceLabels F C γ scaleCoeff Q)
    (touch : y.2.1.val ≤ j.val + 1 ∨ y.2.1.val = m) :
    y ∈ displayedSourceLabels F C γ scaleCoeff R := by
  classical
  rcases Finset.mem_union.mp used with output | native
  · exact Finset.mem_union_left _ (displayedOutputLabels_of_heldItems C γ scaleCoeff kept held output touch)
  · obtain ⟨x, selected, needed⟩ := Finset.mem_biUnion.mp native
    have same := (displayedNativeFactorLabels_sameBand C γ needed).2
    rw [same] at touch
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨x, displayedOutputLabels_of_heldItems C γ scaleCoeff kept held selected touch, needed⟩)

/-- The whole guard pays the displayed output labels. -/
theorem displayedOutputLabels_kept (kept : HeldDemandsKept R Q)
    {j : Fin m} (held : j ∈ R.retainedJoins) {x : Bool × PacketLabel m}
    (used : x ∈ displayedOutputLabels F C γ scaleCoeff Q)
    (touch : x.2.1.val ≤ j.val + 1 ∨ x.2.1.val = m) :
    x ∈ displayedOutputLabels F C γ scaleCoeff R :=
  displayedOutputLabels_of_heldItems C γ scaleCoeff kept.items held used touch

/-- The whole guard pays the displayed source uses. -/
theorem displayedSourceUses_kept (kept : HeldDemandsKept R Q)
    {j : Fin m} (held : j ∈ R.retainedJoins) {u : PacketDomainUse m}
    (used : u ∈ displayedSourceUses F C γ scaleCoeff Q)
    (touch : u.owner ≤ j ∨ (u.owner.val = j.val + 1 ∧ u.region = .band)) :
    u ∈ displayedSourceUses F C γ scaleCoeff R :=
  displayedSourceUses_of_heldItems C γ scaleCoeff kept.items held used touch

/-- The whole guard pays the displayed source labels. -/
theorem displayedSourceLabels_kept (kept : HeldDemandsKept R Q)
    {j : Fin m} (held : j ∈ R.retainedJoins) {y : Bool × PacketLabel m}
    (used : y ∈ displayedSourceLabels F C γ scaleCoeff Q)
    (touch : y.2.1.val ≤ j.val + 1 ∨ y.2.1.val = m) :
    y ∈ displayedSourceLabels F C γ scaleCoeff R :=
  displayedSourceLabels_of_heldItems C γ scaleCoeff kept.items held used touch

#print axioms displayedSourceLabels_of_heldItems
#print axioms displayedOutputLabels_of_heldItems
#print axioms displayedSourceUses_of_heldItems

end Hilbert16.ExponentialMonomial
