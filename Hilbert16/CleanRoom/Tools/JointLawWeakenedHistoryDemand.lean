import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Tools.JointLawRetainReachedInventory
import Hilbert16.CleanRoom.Tools.JointLawRetainedCeilingMask
/-! # The visible demand of a weakened continued history -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint

variable {m n k : ℕ} {b : Space n}
  {old visible R reached : PacketRequest m n k b}

/-- Expose the reached native inventory, with the old visible
ceiling at each previously held join.
Sources: 03-separation.tex:106–112,142–147,191–205,1107–1115;
04-calculus.tex:34–77. -/
def weakenedHistoryDemand (old visible R reached : PacketRequest m n k b) : PacketRequest m n k b :=
  requestWithRetainedCeilings visible (retainReachedInventory old visible R reached)

-- Reached controls stay on the native side; the old visible ceilings
-- govern the exposed request at its retained joins.
theorem weakenedHistoryDemand_pays
    (paid : PaysFiniteRequest visible old) (joins : old.retainedJoins = visible.retainedJoins)
    (later : LaterRequestExtension visible R) (advance : LaterRequestExtension old reached)
    (asked : R.Refines reached) :
    let W := weakenedHistoryDemand old visible R reached
    PaysFiniteRequest W reached ∧ LaterRequestExtension visible W ∧ R.Refines W := by
  let base := retainReachedInventory old visible R reached
  let W := weakenedHistoryDemand old visible R reached
  have reachedAngle (j : Fin m) : reached.maximumJoinEpsilon j ≤ visible.maximumJoinEpsilon j :=
    (advance.1.2.2.2.2.2.1 j).trans (paid.refines.2.2.2.2.2.1 j)
  obtain ⟨hl, hj, hd, hu, hw, _, ht, hn, hjet, hTaylor, hb, hs, hg, domains⟩ :=
    (retainReachedInventory_refines (native := old) (visible := visible) (demand := R) (reached := reached))
  have pays : PaysFiniteRequest W reached := by
    refine ⟨⟨hl, hj, hd, hu, hw, ?_, ht, hn, hjet, hTaylor, hb, hs, hg, domains⟩,
      fun _ h => h, le_rfl, le_rfl⟩
    intro j
    change reached.maximumJoinEpsilon j ≤
      if j ∈ visible.retainedJoins then visible.maximumJoinEpsilon j else reached.maximumJoinEpsilon j
    split
    next _ => exact reachedAngle j
    next _ => exact le_rfl
  have finer := paid.refines.trans advance.1
  obtain ⟨labels, indices, words, uses, side, epsilon, transitions, norms,
    jets, order, backstep, small, large, domainRequirements⟩ := finer
  obtain ⟨l', j', w', u', s', e', t', n', a', b', c', d', f', g'⟩ := asked
  refine ⟨pays, ⟨⟨fun _ h => mem_retainedReachedLabel.mpr ⟨labels h, Or.inl h⟩,
    indices, words, fun u h => mem_retainedReachedUse.mpr ⟨uses u h, Or.inl h⟩, side, ?_,
    fun t h => mem_retainedReachedTransition.mpr ⟨transitions t h, Or.inl h⟩,
    fun _ h => mem_retainedReachedNormalization.mpr ⟨norms h, Or.inl h⟩,
    jets, order, backstep, small, large, domainRequirements⟩,
    ?_, fun _ h => advance.2.2.1 _ (paid.buffers _ h), advance.2.2.2.1.trans paid.safe,
    paid.collar.trans advance.2.2.2.2.1, ?_, ?_⟩,
    ⟨fun _ h => mem_retainedReachedLabel.mpr ⟨l' h, Or.inr (Or.inl h)⟩,
    j', w', fun u h => mem_retainedReachedUse.mpr ⟨u' u h, Or.inr (Or.inl h)⟩, s', ?_,
    fun t h => mem_retainedReachedTransition.mpr ⟨t' t h, Or.inr (Or.inl h)⟩,
    fun _ h => mem_retainedReachedNormalization.mpr ⟨n' h, Or.inr (Or.inl h)⟩,
    a', b', c', d', f', g'⟩⟩
  · intro j
    change (if j ∈ visible.retainedJoins then visible.maximumJoinEpsilon j else reached.maximumJoinEpsilon j)
      ≤ visible.maximumJoinEpsilon j
    split
    next _ => exact le_rfl
    next _ => exact epsilon j
  · intro j held
    change visible.maximumJoinEpsilon j ≤
      if j ∈ visible.retainedJoins then visible.maximumJoinEpsilon j else reached.maximumJoinEpsilon j
    rw [if_pos held]
  · intro n hn fresh j held l hl
    obtain ⟨listed, kept | requested | nativeNew⟩ := mem_retainedReachedNormalization.mp
      (show n ∈ base.normalizations from hn)
    · exact (fresh kept).elim
    · exact later.2.2.2.2.2.1 n requested fresh j held l hl
    · exact advance.2.2.2.2.2.1 n listed nativeNew j (joins.symm ▸ held) l hl
  · intro t ht held
    obtain ⟨listed, kept | requested | nativeNew⟩ := mem_retainedReachedTransition.mp
      (show t ∈ base.transitions from ht)
    · exact kept
    · exact later.2.2.2.2.2.2 t requested held
    · exact (nativeNew (advance.2.2.2.2.2.2 t listed (joins.symm ▸ held))).elim
  · intro j
    change (if j ∈ visible.retainedJoins then visible.maximumJoinEpsilon j else reached.maximumJoinEpsilon j)
      ≤ R.maximumJoinEpsilon j
    split
    next held => exact later.2.1 j held
    next _ => exact e' j

#print axioms weakenedHistoryDemand_pays

end Hilbert16.CleanRoom.JointGrowth
