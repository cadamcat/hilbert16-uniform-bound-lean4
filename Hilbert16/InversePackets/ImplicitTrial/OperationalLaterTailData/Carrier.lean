import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.HeldPreparationLists
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.SourcePlanKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.DerivTails
/-! # Finite carriers for a source-truncated tail at its own band -/

noncomputable section

namespace Hilbert16.InversePackets.OperationalLaterTailData

open Hilbert16.Blueprint Hilbert16.OwningSymbols Set
open private childEntry_eq_parentEntry transition_label_entry from Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

def rootLabel (p : Fin m) : PacketLabel m := ⟨p.castSucc, 0⟩

def predecessorOwner (p : Fin m) (hp : 0 < p.val) : Fin m := ⟨p.val - 1, by omega⟩

def rootFringeUse (p : Fin m) (hp : 0 < p.val) (sign : Bool) : PacketDomainUse m :=
  { sign := sign, label := rootLabel p, backgroundNode := none,
    owner := predecessorOwner p hp, region := .fringe }

def predecessorFringeUses (p : Fin m) : List (PacketDomainUse m) :=
  if hp : 0 < p.val then [rootFringeUse p hp true, rootFringeUse p hp false] else []

theorem predecessorFringe_mem (p : Fin m) (sign : Bool) (j : Fin m)
    (hj : j.val + 1 = p.val) :
    ({sign := sign, label := ⟨p.castSucc, 0⟩, backgroundNode := none,
      owner := j, region := .fringe} : PacketDomainUse m) ∈ predecessorFringeUses p := by
  have hp : 0 < p.val := by omega
  have howner : j = predecessorOwner p hp := by
    apply Fin.ext
    simp only [predecessorOwner]
    omega
  subst howner
  have huse :
      ({sign := sign, label := ⟨p.castSucc, 0⟩, backgroundNode := none,
        owner := predecessorOwner p hp, region := .fringe} : PacketDomainUse m) =
        rootFringeUse p hp sign := rfl
  rw [huse, predecessorFringeUses, dite_eq_left hp]
  cases sign with
  | true => exact List.mem_cons_self
  | false => exact List.mem_cons_of_mem (rootFringeUse p hp true) List.mem_cons_self

def cutUses (V : PacketAtlas Tag F n b) (R : PacketRequest m n k b) :
    List (PacketDomainUse m) :=
  R.transitions.flatMap fun t =>
    (sourcePrefixTruncation V.tree t.sign t.band t.prefixValues t.budget).terms.toList.map
      fun a =>
        { sign := t.sign
          label := PacketLabel.child t.band t.prefixValues a
          backgroundNode := none
          owner := t.band
          region := .fringe }

theorem cut_mem (V : PacketAtlas Tag F n b) (R : PacketRequest m n k b)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (a : ℝ)
    (ha : a ∈ (sourcePrefixTruncation V.tree t.sign t.band t.prefixValues t.budget).terms) :
    ({sign := t.sign, label := PacketLabel.child t.band t.prefixValues a,
      backgroundNode := none, owner := t.band, region := .fringe} : PacketDomainUse m) ∈
      cutUses V R := by
  exact List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩⟩

open Classical in
def carrier (p : Fin m) (V : PacketAtlas Tag F n b) (R : PacketRequest m n k b) :
    PacketRequest m n k b :=
  { R with
    labels := R.labels ∪ {(true, rootLabel p), (false, rootLabel p)}
    domainUses := R.domainUses ++ (predecessorFringeUses p ++ cutUses V R).filter
      (fun u => decide (u ∉ R.domainUses)) }

theorem carrier_refines (p : Fin m) (V : PacketAtlas Tag F n b) (R : PacketRequest m n k b) :
    R.Refines (carrier p V R) :=
  ⟨Finset.subset_union_left, subset_rfl, subset_rfl,
    fun _ hu => List.mem_append_left _ hu, le_rfl, fun _ => le_rfl, fun _ ht => ht,
    subset_rfl, le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl, fun _ h => h⟩

/-- The selected predecessor and transition fringes are paid in the carrier. -/
theorem mem_carrier_uses (p : Fin m) (V : PacketAtlas Tag F n b) (R : PacketRequest m n k b)
    (u : PacketDomainUse m) :
    u ∈ (carrier p V R).domainUses ↔
      u ∈ R.domainUses ∨ u ∈ predecessorFringeUses p ∨ u ∈ cutUses V R := by
  classical
  simp only [carrier, List.mem_append, List.mem_filter, decide_eq_true_eq]
  tauto

/-- The carrier preserves the paid demands when continuing the same tail.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:101–127,291–304. -/
theorem carrier_heldDemandsKept (p : Fin m) (V : PacketAtlas Tag F n b)
    {R Q : PacketRequest m n k b} (kept : HeldDemandsKept R Q) :
    HeldDemandsKept (carrier p V R) (carrier p V Q) := by
  classical
  refine ⟨kept.words, ⟨?_, ?_, kept.items.normalizations, ?_, kept.items.earlierTransitions⟩, ?_⟩
  · intro j hj l mem touches
    rcases Finset.mem_union.mp mem with asked | root
    · exact Finset.mem_union_left _ (kept.items.labels j hj l asked touches)
    · exact Finset.mem_union_right _ root
  · intro j hj u mem touches
    rw [mem_carrier_uses] at mem ⊢
    rcases mem with asked | root | child
    · exact Or.inl (kept.items.uses j hj u asked touches)
    · exact Or.inr (Or.inl root)
    · simp only [cutUses, List.mem_flatMap, List.mem_map] at child
      obtain ⟨t, ht, a, ha, rfl⟩ := child
      have before : t.band ≤ j := by
        rcases touches with earlier | ⟨_, region⟩
        · exact earlier
        · cases region
      exact Or.inr (Or.inr (cut_mem V R t (kept.items.earlierTransitions j hj t ht before) a
        (Finset.mem_toList.mp ha)))
  · intro j hj t mem before fresh
    exact Finset.mem_union_left _ (kept.items.transitions j hj t mem before fresh)
  · intro j hj
    obtain ⟨labels, uses, transitions⟩ := kept.entries j hj
    refine ⟨?_, ?_, ?_⟩
    · intro x listed fresh deeper
      rcases Finset.mem_union.mp listed with asked | root
      · exact Finset.mem_union_left _ (labels x asked (fun old => fresh (Finset.mem_union_left _ old)) deeper)
      · exact (fresh (Finset.mem_union_right _ root)).elim
    · intro u used fresh owned later
      rw [mem_carrier_uses] at used fresh
      rcases used with asked | root | child
      · exact (uses u asked (fun old => fresh (Or.inl old)) owned later).imp id
          (fun old => Finset.mem_union_left _ old)
      · exact (fresh (Or.inr (Or.inl root))).elim
      · simp only [cutUses, List.mem_flatMap, List.mem_map] at child
        obtain ⟨t, ht, a, ha, rfl⟩ := child
        have new : t ∉ R.transitions := fun old =>
          fresh (Or.inr (Or.inr (cut_mem V R t old a (Finset.mem_toList.mp ha))))
        refine Or.inr (Finset.mem_union_left _ ?_)
        have same := childEntry_eq_parentEntry t a j later
        dsimp only at same ⊢
        rw [same]
        exact transition_label_entry kept.items kept.entries hj t ht new later
    · intro t asked fresh deeper
      exact Finset.mem_union_left _ (transitions t asked fresh deeper)

structure FinitePreparation (p : Fin m) (V : PacketAtlas Tag F n b)
    (R : PacketRequest m n k b) where
  plan : PlannedPacketRequest C R
  controls : plan.working.ControlsSame R
  roots : ∀ sign, (sign, rootLabel p) ∈ plan.working.labels
  root_fringe : ∀ sign (j : Fin m), j.val + 1 = p.val →
    ({sign := sign, label := ⟨p.castSucc, 0⟩, backgroundNode := none,
      owner := j, region := .fringe} : PacketDomainUse m) ∈ plan.working.domainUses
  child_use : ∀ t ∈ plan.working.transitions, ∀ a ∈
      (sourcePrefixTruncation V.tree t.sign t.band t.prefixValues t.budget).terms,
    ({sign := t.sign, label := PacketLabel.child t.band t.prefixValues a,
      backgroundNode := none, owner := t.band, region := .fringe} : PacketDomainUse m) ∈
        plan.working.domainUses

def finitePreparation (p : Fin m) (V : PacketAtlas Tag F n b) (R : PacketRequest m n k b) :
    FinitePreparation (C := C) p V R := by
  classical
  let I := buildInitialSourcePlan C (carrier p V R)
  let P : PlannedPacketRequest C R := {
    I.toPlannedPacketRequest with
    refines := (carrier_refines p V R).trans I.refines }
  refine ⟨P, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro sign
    apply I.refines.1
    apply Finset.mem_union_right
    cases sign <;> simp [rootLabel]
  · intro sign j hj
    exact I.refines.2.2.2.1 _
      ((mem_carrier_uses p V R _).mpr (Or.inr (Or.inl (predecessorFringe_mem p sign j hj))))
  · intro t ht a ha
    exact I.refines.2.2.2.1 _
      ((mem_carrier_uses p V R _).mpr (Or.inr (Or.inr (cut_mem V R t ht a ha))))

/-- Planning the two carriers preserves the held domains of the selected tail. -/
theorem finitePreparation_heldDemandsKept (p : Fin m) (V : PacketAtlas Tag F n b)
    {R Q : PacketRequest m n k b} (kept : HeldDemandsKept R Q) :
    HeldDemandsKept (finitePreparation (C := C) p V R).plan.working
      (finitePreparation (C := C) p V Q).plan.working :=
  buildInitialSourcePlan_heldDemandsKept C (carrier_heldDemandsKept p V kept)

/-- Reusing the selected tail keeps the same labels and finite uses. -/
theorem finitePreparation_items_idempotent (p : Fin m) (V : PacketAtlas Tag F n b)
    (R : PacketRequest m n k b) :
    let W := (finitePreparation (C := C) p V R).plan.working
    (finitePreparation (C := C) p V W).plan.working.labels = W.labels ∧
      (finitePreparation (C := C) p V W).plan.working.domainUses = W.domainUses := by
  classical
  intro W
  let P := finitePreparation (C := C) p V R
  have labels : W.labels ∪ {(true, rootLabel p), (false, rootLabel p)} = W.labels := by
    apply Finset.union_eq_left.mpr
    intro x mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with rfl | rfl
    · exact P.roots true
    · exact P.roots false
  have empty : ((predecessorFringeUses p ++ cutUses V W).filter fun u =>
      decide (u ∉ W.domainUses)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro u mem
    obtain ⟨added, fresh⟩ := List.mem_filter.mp mem
    apply of_decide_eq_true fresh
    rcases List.mem_append.mp added with root | child
    · unfold predecessorFringeUses at root
      split at root
      next hp =>
        have before : (predecessorOwner p hp).val + 1 = p.val := by
          change p.val - 1 + 1 = p.val
          omega
        simp only [List.mem_cons, List.not_mem_nil, or_false] at root
        rcases root with rfl | rfl
        · exact P.root_fringe true _ before
        · exact P.root_fringe false _ before
      next h => exact (List.not_mem_nil root).elim
    · simp only [cutUses, List.mem_flatMap, List.mem_map] at child
      obtain ⟨t, ht, a, ha, rfl⟩ := child
      exact P.child_use t ht a (Finset.mem_toList.mp ha)
  have paid : carrier p V W = W := by
    unfold carrier
    rw [labels, empty, List.append_nil]
  change (buildInitialSourcePlan C (carrier p V W)).working.labels = W.labels ∧
    (buildInitialSourcePlan C (carrier p V W)).working.domainUses = W.domainUses
  rw [paid]
  exact buildInitialSourcePlan_items_idempotent C (carrier p V R)

/-- The finite preparation lists the fixed zero items of its core. -/
theorem finitePreparation_zeros (p : Fin m) (V : PacketAtlas Tag F n b) (R : PacketRequest m n k b) :
    ListsFixedZeros C (finitePreparation (C := C) p V R).plan.working :=
  listsFixedZeros_buildInitialSourcePlan C (carrier p V R)

/-- A native request behind the finite preparation continues with the next
finite preparation: the lists of the overlay are those already prepared.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:101–127,280–304. -/
theorem finitePreparation_overlay_held (p : Fin m) (V : PacketAtlas Tag F n b)
    {R N Q : PacketRequest m n k b}
    (kept : HeldDemandsKept ((finitePreparation (C := C) p V R).plan.working.overlay N) Q) :
    HeldDemandsKept ((finitePreparation (C := C) p V R).plan.working.overlay N)
      (finitePreparation (C := C) p V Q).plan.working := by
  have next := finitePreparation_heldDemandsKept (C := C) p V kept
  obtain ⟨labels, uses⟩ := finitePreparation_items_idempotent (C := C) p V R
  have lists : ListsItems
      (finitePreparation (C := C) p V ((finitePreparation (C := C) p V R).plan.working.overlay N)).plan.working
      ((finitePreparation (C := C) p V R).plan.working.overlay N) := by
    refine ⟨?_, ?_, fun _ mem => mem⟩
    · intro x mem
      change x ∈ (finitePreparation (C := C) p V R).plan.working.labels
      rw [← labels]
      exact mem
    · intro u mem
      change u ∈ (finitePreparation (C := C) p V R).plan.working.domainUses
      rw [← uses]
      exact mem
  have paid := HeldPreparationItems.monoLists ⟨next.items, next.entries⟩ lists
    Finset.Subset.rfl Finset.Subset.rfl
  exact ⟨next.words, paid.1, paid.2⟩

#print axioms finitePreparation_heldDemandsKept
#print axioms finitePreparation_overlay_held
#print axioms finitePreparation_items_idempotent

end Hilbert16.InversePackets.OperationalLaterTailData
