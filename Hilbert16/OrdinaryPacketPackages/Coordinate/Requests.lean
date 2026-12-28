import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.RequestRooms
/-! # Finite requests of the ordinary coordinate leaf -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint

variable {m n k : ℕ} {b : Space n}

/-- The zero-child fringe use of every requested transition of the coordinate tree. -/
def coordinateTransitionUses (R : PacketRequest m n k b) : List (PacketDomainUse m) :=
  R.transitions.map fun t =>
    { sign := t.sign, label := PacketLabel.child t.band t.prefixValues 0, backgroundNode := none,
      owner := t.band, region := .fringe }

open Classical in
/-- Request each coordinate transition child on its owning fringe.
The label list contains the input labels and the transition parents.
Source: `03-separation.tex:132–147`; `04-calculus.tex:141–158,280–304`. -/
def coordinateSource (R : PacketRequest m n k b) : PacketRequest m n k b :=
  { R with
    domainUses := R.domainUses ++
      (coordinateTransitionUses R).filter (fun u => decide (u ∉ R.domainUses))
    labels := R.labels ∪ (R.transitions.map (fun t => (t.sign,
      (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m)))).toFinset }

theorem mem_coordinateSource_labels {R : PacketRequest m n k b} {x : Bool × PacketLabel m} :
    x ∈ (coordinateSource R).labels ↔
      x ∈ R.labels ∨ ∃ t ∈ R.transitions,
        (t.sign, (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m)) = x := by
  simp only [coordinateSource, Finset.mem_union, List.mem_toFinset, List.mem_map]

theorem mem_coordinateSource_uses {R : PacketRequest m n k b} {u : PacketDomainUse m} :
    u ∈ (coordinateSource R).domainUses ↔
      u ∈ R.domainUses ∨ u ∈ coordinateTransitionUses R := by
  classical
  simp only [coordinateSource, List.mem_append, List.mem_filter, decide_eq_true_eq]
  by_cases old : u ∈ R.domainUses <;> simp [old]

/-- The two requests for the transition are the parent label and the child fringe use. -/
theorem coordinateSource_transition {R : PacketRequest m n k b} {t : TransitionRequest m}
    (asked : t ∈ R.transitions) :
    (t.sign, ⟨t.band.castSucc, t.prefixValues⟩) ∈ (coordinateSource R).labels ∧
      (⟨t.sign, PacketLabel.child t.band t.prefixValues 0, none, t.band, .fringe⟩ : PacketDomainUse m) ∈
        (coordinateSource R).domainUses :=
  ⟨mem_coordinateSource_labels.mpr (Or.inr ⟨t, asked, rfl⟩),
    mem_coordinateSource_uses.mpr (Or.inr (List.mem_map.mpr ⟨t, asked, rfl⟩))⟩

/-- The coordinate preparation preserves the selected items at every held join.
Source: `03-separation.tex:132–147,191–205`; `04-calculus.tex:280–304`. -/
theorem coordinateSource_heldItemsCovered {R Q : PacketRequest m n k b}
    (kept : HeldItemsCovered R Q) :
    HeldItemsCovered (coordinateSource R) (coordinateSource Q) := by
  classical
  have parent {j : Fin m} (held : j ∈ R.retainedJoins) {t : TransitionRequest m}
      (ht : t ∈ Q.transitions) (before : t.band.val ≤ j.val + 1) :
      (t.sign, (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m)) ∈
        (coordinateSource R).labels := by
    by_cases old : t ∈ R.transitions
    · exact mem_coordinateSource_labels.mpr (Or.inr ⟨t, old, rfl⟩)
    · exact mem_coordinateSource_labels.mpr (Or.inl (kept.transitions j held t ht before old))
  refine ⟨?_, ?_, kept.normalizations, ?_, kept.earlierTransitions⟩
  · intro j held x hx touches
    rcases mem_coordinateSource_labels.mp hx with asked | ⟨t, ht, rfl⟩
    · exact mem_coordinateSource_labels.mpr (Or.inl (kept.labels j held x asked touches))
    · exact parent held ht (touches.resolve_right (Nat.ne_of_lt t.band.isLt))
  · intro j held u hu touches
    apply mem_coordinateSource_uses.mpr
    rcases mem_coordinateSource_uses.mp hu with asked | cut
    · exact Or.inl (kept.uses j held u asked touches)
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp cut
      have before : t.band ≤ j := by
        rcases touches with earlier | ⟨_, band⟩
        · exact earlier
        · cases band
      exact Or.inr (List.mem_map.mpr ⟨t, kept.earlierTransitions j held t ht before, rfl⟩)
  · intro j held t ht before _
    exact parent held ht before

/-- Re-preparing a coordinate request keeps its finite source inventory. -/
theorem coordinateSource_items_idempotent (R : PacketRequest m n k b) :
    let W := coordinateSource R
    (coordinateSource W).labels = W.labels ∧
      (coordinateSource W).domainUses = W.domainUses := by
  classical
  intro W
  refine ⟨?_, ?_⟩
  · apply Finset.Subset.antisymm
    · intro x hx
      rcases mem_coordinateSource_labels.mp hx with old | ⟨t, ht, rfl⟩
      · exact old
      · exact mem_coordinateSource_labels.mpr (Or.inr ⟨t, ht, rfl⟩)
    · exact fun _ hx => mem_coordinateSource_labels.mpr (Or.inl hx)
  · have paid : ∀ u ∈ coordinateTransitionUses W, u ∈ W.domainUses := by
      intro u hu
      exact mem_coordinateSource_uses.mpr (Or.inr hu)
    have empty : ((coordinateTransitionUses W).filter fun u => decide (u ∉ W.domainUses)) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro u hu
      obtain ⟨mem, fresh⟩ := List.mem_filter.mp hu
      exact (of_decide_eq_true fresh) (paid u mem)
    change W.domainUses ++ _ = W.domainUses
    rw [empty, List.append_nil]

/-- The selected coordinate request covers all of its original items. -/
theorem coordinateSource_refines (R : PacketRequest m n k b) : R.Refines (coordinateSource R) :=
  ⟨fun _ h => mem_coordinateSource_labels.mpr (Or.inl h), subset_rfl, subset_rfl,
    fun _ h => mem_coordinateSource_uses.mpr (Or.inl h), le_rfl, fun _ => le_rfl,
    fun _ h => h, subset_rfl, le_rfl, le_rfl, le_rfl, Set.Subset.rfl, Set.Subset.rfl, fun _ h => h⟩

/-- A refinement preserves the source and transition occurrences of a coordinate request. -/
theorem coordinateSource_mono {R Q : PacketRequest m n k b} (r : R.Refines Q) :
    (coordinateSource R).Refines (coordinateSource Q) := by
  obtain ⟨labels, joins, words, uses, side, eps, tr, norm, jet, tay, back, small, large, req⟩ := r
  refine ⟨?_, joins, words, ?_, side, eps, tr, norm, jet, tay, back, small, large, req⟩
  · intro l asked
    apply mem_coordinateSource_labels.mpr
    rcases mem_coordinateSource_labels.mp asked with listed | ⟨t, paid, rfl⟩
    · exact Or.inl (labels listed)
    · exact Or.inr ⟨t, tr t paid, rfl⟩
  · intro u asked
    apply mem_coordinateSource_uses.mpr
    rcases mem_coordinateSource_uses.mp asked with original | cut
    · exact Or.inl (uses u original)
    · obtain ⟨t, paid, rfl⟩ := List.mem_map.mp cut
      exact Or.inr (List.mem_map.mpr ⟨t, tr t paid, rfl⟩)

/-- The prepared request of the coordinate leaf: the request with the
transition uses of the coordinate tree, on the ordinary room cut to the ball of
radius one about the germ. -/
def coordinatePrepare (R : PacketRequest m n k b) : PacketRequest m n k b :=
  requestWithRoom (coordinateSource R) (ballRoom R.ordinary 1 one_pos)

/-- Restricting the ordinary room preserves the selected items of the coordinate preparation. -/
theorem coordinatePrepare_heldItemsCovered {R Q : PacketRequest m n k b}
    (kept : HeldItemsCovered R Q) :
    HeldItemsCovered (coordinatePrepare R) (coordinatePrepare Q) := by
  obtain ⟨labels, uses, normalizations, transitions, earlierTransitions⟩ :=
    coordinateSource_heldItemsCovered kept
  exact ⟨labels, uses, normalizations, transitions, earlierTransitions⟩

#print axioms coordinatePrepare_heldItemsCovered
#print axioms coordinateSource_items_idempotent

end Hilbert16.OrdinaryPacketPackages
