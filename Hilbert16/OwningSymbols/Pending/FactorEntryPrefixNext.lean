import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.AncestorsAnnounced
import Hilbert16.OwningSymbols.ChildAncestorProjectionCheck
import Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes
import Hilbert16.OwningSymbols.Pending.BandParentEntries
import Hilbert16.OwningSymbols.Pending.FactorEntryPrefix
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.PacketCalculus.RawProductTree
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Entering prefixes of the factors of listed product labels

Source: 04-calculus.tex:245–268,280–304.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open private labelAtDepth_congr from Hilbert16.OwningSymbols.Pending.BandParentEntries

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem labelAtDepth_snoc {j : Fin m} (α : Space j.val) (a : ℝ)
    {e : ℕ} (depth : e ≤ j.val) :
    labelAtDepth (PacketLabel.child j α a) e (depth.trans (Nat.le_succ _)) =
      labelAtDepth ⟨j.castSucc, α⟩ e depth := by
  refine Sigma.ext (Fin.ext rfl) (heq_of_eq ?_)
  funext i
  change (PacketLabel.child j α a).2 (Fin.castLE depth i).castSucc = α (Fin.castLE depth i)
  unfold PacketLabel.child
  dsimp only
  rw [Fin.snoc_castSucc]

private theorem parentLabelAtDepth (t : TransitionRequest m) {e : ℕ}
    (depth : e ≤ t.band.val) (same : e = t.band.val) :
    labelAtDepth ⟨t.band.castSucc, t.prefixValues⟩ e depth = ⟨t.band.castSucc, t.prefixValues⟩ := by
  subst e
  rfl

private theorem enteringTransitionPrefix {L R : PacketRequest m n k b}
    (kept : HeldItemsCovered L R) (announced : HeldMainEntryPrefixes L R)
    {j : Fin m} (held : j ∈ L.retainedJoins) {t : TransitionRequest m}
    (asked : t ∈ R.transitions) (fresh : t ∉ L.transitions) (later : j < t.band) :
    (t.sign, labelAtDepth ⟨t.band.castSucc, t.prefixValues⟩ (j.val + 1)
      (Nat.succ_le_of_lt (Fin.lt_def.mp later))) ∈ L.labels := by
  by_cases same : t.band.val = j.val + 1
  · rw [parentLabelAtDepth t _ same.symm]
    exact kept.transitions j held t asked same.le fresh
  · exact (announced j held).2.2 t asked fresh
      (lt_of_le_of_ne (Nat.succ_le_of_lt (Fin.lt_def.mp later)) (Ne.symm same))

private theorem factorTransitionUses_keepsEntryPrefixes
    (V₁ V₂ : PacketAtlas Tag F n b) (left : Bool)
    {L R : PacketRequest m n k b} (kept : HeldItemsCovered L R) (announced : HeldMainEntryPrefixes L R)
    {j : Fin m} (held : j ∈ L.retainedJoins) {u : PacketDomainUse m}
    (mem : u ∈ factorTransitionUses V₁ V₂ left R)
    (new : u ∉ factorTransitionUses V₁ V₂ left L) (later : j < u.owner) :
    (u.sign, labelAtDepth u.label (min u.label.1.val (j.val + 1)) (min_le_left _ _)) ∈
      (factorRequest V₁ V₂ left L).labels := by
  classical
  simp only [factorTransitionUses, List.mem_append, List.mem_flatMap, List.mem_map] at mem new
  rcases mem with ⟨t, ht, a, ha, q, hq, rfl⟩ | ⟨t, ht, q, hq, used⟩
  · have fresh : t ∉ L.transitions := fun old => new (Or.inl ⟨t, old, a, ha, q, hq, rfl⟩)
    have depth : j.val + 1 ≤ t.band.val := Nat.succ_le_of_lt (Fin.lt_def.mp later)
    have clip : min (nextLevel t.band).val (j.val + 1) = j.val + 1 :=
      min_eq_right (depth.trans (Nat.le_succ _))
    let factor : PacketLabel m := ⟨nextLevel t.band, if left then q.1 else q.2⟩
    change (t.sign, labelAtDepth factor (min (nextLevel t.band).val (j.val + 1)) _) ∈ _
    rw [labelAtDepth_congr factor clip (he := depth.trans (Nat.le_succ _))]
    apply factorListedLabels_mem_of_prefix V₁ V₂ left
      (α := PacketLabel.child t.band t.prefixValues a) (Finset.mem_toList.mp hq)
    rw [labelAtDepth_snoc _ _ depth]
    exact enteringTransitionPrefix kept announced held ht fresh later
  · have fresh : t ∉ L.transitions := fun old => new (Or.inr ⟨t, old, q, hq, used⟩)
    have owner : u.owner = t.band := by
      rcases List.mem_cons.mp used with rfl | child
      · rfl
      · obtain ⟨a, _, rfl⟩ := List.mem_map.mp child
        rfl
    have after : j < t.band := owner ▸ later
    have depth : j.val + 1 ≤ t.band.val := Nat.succ_le_of_lt (Fin.lt_def.mp after)
    have parent := factorListedLabels_mem_of_prefix V₁ V₂ left (Finset.mem_toList.mp hq)
      depth (enteringTransitionPrefix kept announced held ht fresh after)
    rcases List.mem_cons.mp used with rfl | child
    · let factor : PacketLabel m := ⟨t.band.castSucc, if left then q.1 else q.2⟩
      change (t.sign, labelAtDepth factor (min t.band.val (j.val + 1)) _) ∈ _
      have same := labelAtDepth_congr factor (min_eq_right depth)
        (hd := min_le_left t.band.val (j.val + 1)) (he := depth)
      exact (congrArg (fun l : PacketLabel m => (t.sign, l) ∈ (factorRequest V₁ V₂ left L).labels)
        same).mpr parent
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp child
      have clip : min (nextLevel t.band).val (j.val + 1) = j.val + 1 :=
        min_eq_right (depth.trans (Nat.le_succ _))
      let factor := PacketLabel.child t.band (if left then q.1 else q.2) a
      change (t.sign, labelAtDepth factor (min (nextLevel t.band).val (j.val + 1)) _) ∈ _
      have same := (labelAtDepth_congr factor clip
        (hd := min_le_left (nextLevel t.band).val (j.val + 1))
        (he := depth.trans (Nat.le_succ _))).trans
        (labelAtDepth_snoc (if left then q.1 else q.2) a depth)
      exact (congrArg (fun l : PacketLabel m => (t.sign, l) ∈ (factorRequest V₁ V₂ left L).labels)
        same).mpr parent

/-- Factor requests carry each new entering prefix from the corresponding
listed product parent, including both source cuts at a transition. -/
theorem factorRequest_keepsHeldEntryPrefixes (V₁ V₂ : PacketAtlas Tag F n b) (left : Bool)
    {L R : PacketRequest m n k b} (kept : HeldItemsCovered L R) (announced : HeldMainEntryPrefixes L R) :
    HeldMainEntryPrefixes (factorRequest V₁ V₂ left L) (factorRequest V₁ V₂ left R) := by
  classical
  intro j held
  have heldInput : j ∈ L.retainedJoins := held
  refine ⟨factorListedLabels_keepsEntryPrefixes V₁ V₂ left announced j heldInput, ?_, ?_⟩
  · intro u used new main later
    simp only [factorRequest, List.mem_append] at used new
    rcases used with mapped | cut
    · obtain ⟨v, hv, mapped⟩ := List.mem_flatMap.mp mapped
      cases node : v.backgroundNode with
      | none =>
        simp only [node, List.mem_map] at mapped
        obtain ⟨q, hq, rfl⟩ := mapped
        have fresh : v ∉ L.domainUses := by
          intro old
          apply new
          left
          apply List.mem_flatMap.mpr
          exact ⟨v, old, by simp only [node, List.mem_map]; exact ⟨q, hq, rfl⟩⟩
        exact factorListedLabels_mem_of_prefix V₁ V₂ left (Finset.mem_toList.mp hq)
          (min_le_left _ _) ((announced j heldInput).2.1 v hv fresh node later)
      | some l =>
        simp only [node, List.mem_singleton] at mapped
        subst u
        exact (Option.some_ne_none l (node.symm.trans main)).elim
    · exact factorTransitionUses_keepsEntryPrefixes V₁ V₂ left kept announced heldInput cut
        (fun old => new (Or.inr old)) later
  · intro t asked fresh deeper
    simp only [factorRequest, List.mem_flatMap, List.mem_map] at asked fresh
    obtain ⟨origin, mem, q, hq, rfl⟩ := asked
    have new : origin ∉ L.transitions := fun old => fresh ⟨origin, old, q, hq, rfl⟩
    exact factorListedLabels_mem_of_prefix V₁ V₂ left (Finset.mem_toList.mp hq) deeper.le
      ((announced j heldInput).2.2 origin mem new deeper)

theorem factorRequest_onlyMainUses (V₁ V₂ : PacketAtlas Tag F n b) (left : Bool)
    {R : PacketRequest m n k b}
    (onlyMain : ∀ u ∈ R.domainUses, u.backgroundNode = none) :
    ∀ u ∈ (factorRequest V₁ V₂ left R).domainUses, u.backgroundNode = none := by
  intro u asked
  rcases List.mem_append.mp asked with mapped | cut
  · obtain ⟨v, paid, hit⟩ := List.mem_flatMap.mp mapped
    have main := onlyMain v paid
    simp only [main, List.mem_map] at hit
    obtain ⟨_, _, rfl⟩ := hit
    rfl
  · simp only [factorTransitionUses, List.mem_append, List.mem_flatMap, List.mem_map] at cut
    rcases cut with ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, item⟩
    · rfl
    · rcases List.mem_cons.mp item with rfl | child
      · rfl
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp child
        rfl

/-- A factor request of main occurrences has the owned-use entering prefixes.
New transition fringe uses are carried by the frame of the original request. -/
theorem factorRequest_keepsOwnedEntryPrefixes (V₁ V₂ : PacketAtlas Tag F n b) (left : Bool)
    {L R : PacketRequest m n k b} (kept : HeldItemsCovered L R) (announced : HeldMainEntryPrefixes L R)
    (onlyMain : ∀ u ∈ R.domainUses, u.backgroundNode = none) :
    HeldOwnedEntryPrefixes (factorRequest V₁ V₂ left L) (factorRequest V₁ V₂ left R) := by
  intro j join
  obtain ⟨labels, uses, transitions⟩ := factorRequest_keepsHeldEntryPrefixes V₁ V₂ left kept announced j join
  refine ⟨labels, ?_, transitions⟩
  intro u asked fresh _ owner
  exact Or.inr (uses u asked fresh (factorRequest_onlyMainUses V₁ V₂ left onlyMain u asked) owner)

#print axioms factorRequest_keepsHeldEntryPrefixes
#print axioms factorRequest_keepsOwnedEntryPrefixes

end Hilbert16.OwningSymbols
