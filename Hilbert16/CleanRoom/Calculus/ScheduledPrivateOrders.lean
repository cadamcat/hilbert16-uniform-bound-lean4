import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PlannedRoomFits
import Hilbert16.CleanRoom.Calculus.PreparedWindowComparisonAtCut
import Hilbert16.CleanRoom.Calculus.ScheduledAllActive
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.OrdinaryPacketPackages.Affine.Words
/-! # Higher finite jets on a fixed list of items

Starting with one selected answer, increase only the word and numerical
orders in a private estimate. The same ordinary box and all retained
angles are available. The precision and the bounds for the working orders
are chosen before the backstep and side weight for this estimate.
Source: `03-separation.tex:91–147,191–205`,
`04-calculus.tex:34–77,223–231,494–537,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {g : Fin v → PacketRequest m n k b → ℝ} {D : PreparedListAnswerData V Y g}

def addOrders (R : ListRequest m n k v b) (N J : ℕ) (back side : ℝ) : ListRequest m n k v b where
  controls := { R.controls with
    jetOrder := max R.controls.jetOrder J
    taylorOrder := max R.controls.taylorOrder J
    backstep := max R.controls.backstep back
    backstep_positive := R.controls.backstep_positive.trans_le (le_max_left _ _)
    minimumSideWeight := max R.controls.minimumSideWeight side
    minimumSideWeight_positive := R.controls.minimumSideWeight_positive.trans_le (le_max_left _ _) }
  items e := { R.items e with
    derivatives := (R.items e).derivatives ∪ wordsUpTo N
    derivatives_sublist := by
      intro w hw x sub
      rcases Finset.mem_union.mp hw with old | more
      · exact Finset.mem_union_left _ ((R.items e).derivatives_sublist w old x sub)
      exact Finset.mem_union_right _ (mem_wordsUpTo.mpr (sub.length_le.trans (mem_wordsUpTo.mp more))) }

theorem addOrders_later (R : ListRequest m n k v b) (N J : ℕ) (back side : ℝ) (i : Fin v) :
    LaterRequestExtension (R.member i) ((addOrders R N J back side).member i) ∧
    HeldItemsCovered (R.member i) ((addOrders R N J back side).member i) :=
  ⟨⟨⟨subset_rfl, subset_rfl, Finset.subset_union_left, fun _ h => h, le_max_left _ _, fun _ => le_rfl,
      fun _ h => h, subset_rfl, le_max_left _ _, le_max_left _ _, le_max_left _ _, subset_rfl,
      subset_rfl, fun _ h => h⟩, fun _ _ => le_rfl, fun _ h => h, le_rfl, le_rfl,
      fun _ mem new => (new mem).elim, fun _ mem _ => mem⟩,
    fun _ _ _ used _ => used, fun _ _ _ used _ => used, fun _ _ _ used => Or.inl used,
    fun _ _ _ used _ fresh => (fresh used).elim, fun _ _ _ used _ => used⟩

theorem UniformFloors.privateOrders (full : D.UniformFloors)
    (a : D.Answer) (part : Set (Fin v)) (some : part.Nonempty) (on : D.On a part) (N J : ℕ) :
    let O := (D.working a).controls
    ∃ (B : ℕ) (r : ℝ) (pos : 0 < r), ∀ back side : ℝ, ∃ next : D.Answer,
      let W := (D.working next).controls
      D.On next part ∧ D.FullFloor next part r pos ∧
      (∀ i ∈ part, LaterRequestExtension ((D.working a).member i) ((D.working next).member i)) ∧
      (∀ i ∈ part, wordsUpTo N ⊆ ((D.working next).member i).derivatives) ∧
      W.ordinary.larger = O.ordinary.larger ∧ W.retainedJoins = O.retainedJoins ∧
      (∀ j ∈ O.retainedJoins, W.maximumJoinEpsilon j = O.maximumJoinEpsilon j) ∧
      J ≤ W.jetOrder ∧ J ≤ W.taylorOrder ∧ W.jetOrder ≤ B ∧ W.taylorOrder ≤ B ∧
      D.reserve next ≤ B ∧ back ≤ W.backstep ∧ side ≤ W.minimumSideWeight := by
  intro O
  let T := max (max O.jetOrder J) (max O.taylorOrder J)
  obtain ⟨B, r, pos, select⟩ := full.later a part some on (addOrders (D.working a) N J 0 0) T
  refine ⟨B, r, pos, fun back side => ?_⟩
  let R := addOrders (D.working a) N J back side
  have move := addOrders_later (D.working a) N J back side
  obtain ⟨x, ⟨active, pays, joins, fit⟩, paid, bounds⟩ :=
    select R rfl (fun _ _ => rfl) (le_max_left _ _) (le_max_right _ _)
      (fun i _ => (move i).1) (fun i _ => (move i).2)
      (fun _ _ _ _ => ⟨fun _ h fresh => (fresh h).elim, fun _ h fresh => (fresh h).elim,
        fun _ h fresh => (fresh h).elim⟩)
  obtain ⟨e, he⟩ := some
  have larger := (fit (fun i _ => ordinaryRoomFits_self (Y i).core ((D.working a).member i))).1
  have later := (pays e he).2
  have controls := (refines_iff.mp (pays e he).1.refines).1
  refine ⟨x, active, paid, fun i hi => (pays i hi).2, fun i hi =>
    Finset.subset_union_right.trans (pays i hi).1.refines.2.2.1,
    Subset.antisymm (refines_iff.mp later.1).1.larger larger, joins, fun j hj =>
      le_antisymm ((refines_iff.mp later.1).1.angle j) (later.2.1 j hj),
    (le_max_right _ _).trans controls.jet, (le_max_right _ _).trans controls.taylor,
    bounds.1.1, bounds.1.2, bounds.2, (le_max_right _ _).trans controls.backstep, (le_max_right _ _).trans controls.side⟩

#print axioms addOrders_later
#print axioms UniformFloors.privateOrders

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData
