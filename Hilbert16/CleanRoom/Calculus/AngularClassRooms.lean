import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularOrderBound
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.AskedAllBands
import Hilbert16.CleanRoom.Calculus.AskedReads
import Hilbert16.CleanRoom.Calculus.GapDemands
import Hilbert16.CleanRoom.Calculus.PositiveAngularUpTo
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OrdinaryPacketPackages.Affine.Words
/-! # A common ordinary room over a finite bound of the requests

The ordinary room may be chosen at each set of words and orders. For a finite
bound of these data, the intersection of the rooms of the finitely many
classes works for their requests. Source: `03-separation.tex:91–98`;
`04-calculus.tex:34–77,417–429,494–537`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Bounds and ceilings for finitely many classes of orders and words may
also keep a common room, by intersecting the rooms of the classes. -/
theorem ceiling_room_upTo {R : PacketRequest m n k b}
    (Φ : ℕ → Set (ComplexSpace n) → PacketRequest m n k b → Prop)
    (mono : ∀ a a' U U' R', a ≤ a' → U' ⊆ U → Φ a U R' → Φ a' U' R')
    (ceilings : ∀ words : PacketRequest m n k b, KeepsLabels R words →
      ∃ (U : Set (ComplexSpace n)) (bound : ℕ) (ceiling : Fin m → ℝ),
        IsOpen U ∧ complexify b ∈ U ∧ (∀ j, 0 < ceiling j) ∧
        ∀ R' : PacketRequest m n k b, words.SameBeforeCeiling R' →
          (∀ j ∈ R'.retainedJoins, R'.maximumJoinEpsilon j ≤ ceiling j) → Φ bound U R')
    (T : ℕ) :
    ∃ (U : Set (ComplexSpace n)) (bound : ℕ) (ceiling : Fin m → ℝ),
      IsOpen U ∧ complexify b ∈ U ∧ (∀ j, 0 < ceiling j) ∧
      ∀ R' : PacketRequest m n k b, KeepsLabels R R' → R'.OrdersBelow T →
        (∀ j ∈ R'.retainedJoins, R'.maximumJoinEpsilon j ≤ ceiling j) → Φ bound U R' := by
  classical
  let data := ordersBelowData (n := n) (k := k) T
  have rep (x : Finset (List (ComplexDerivativeSlot (n + k))) × ℕ × ℕ) :
      ∃ (U : Set (ComplexSpace n)) (bound : ℕ) (ceiling : Fin m → ℝ),
        IsOpen U ∧ complexify b ∈ U ∧ (∀ j, 0 < ceiling j) ∧
        ∀ R' : PacketRequest m n k b, KeepsLabels R R' →
          (R'.derivatives, R'.jetOrder, R'.taylorOrder) = x →
          (∀ j ∈ R'.retainedJoins, R'.maximumJoinEpsilon j ≤ ceiling j) → Φ bound U R' := by
    by_cases represented : ∃ words : PacketRequest m n k b, KeepsLabels R words ∧
        (words.derivatives, words.jetOrder, words.taylorOrder) = x
    · obtain ⟨words, keepsWords, eqWords⟩ := represented
      obtain ⟨U, bound, ceiling, opened, contains, positive, holds⟩ := ceilings words keepsWords
      refine ⟨U, bound, ceiling, opened, contains, positive, fun R' keeps eq small => ?_⟩
      have same := eq.trans eqWords.symm
      exact holds R' (KeepsLabels.sameBeforeCeiling keepsWords keeps
        (congrArg Prod.fst same) (congrArg (fun p => p.2.1) same) (congrArg (fun p => p.2.2) same)) small
    · exact ⟨univ, 0, fun _ => 1, isOpen_univ, mem_univ _, fun _ => one_pos,
        fun R' keeps eq _ => (represented ⟨R', keeps, eq⟩).elim⟩
  choose U bound ceiling opened contains positive holds using rep
  have nonempty : data.Nonempty :=
    ⟨(∅, 0, 0), Finset.mem_product.mpr ⟨Finset.empty_mem_powerset _, Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.succ_pos _), Finset.mem_range.mpr (Nat.succ_pos _)⟩⟩⟩
  refine ⟨⋂ x ∈ data, U x, data.sup bound, fun j => data.inf' nonempty fun x => ceiling x j,
    isOpen_biInter_finset fun x _ => opened x, mem_iInter₂.mpr fun x _ => contains x,
    fun j => (Finset.lt_inf'_iff nonempty).mpr fun x _ => positive x j,
    fun R' keeps below small => ?_⟩
  let x := (R'.derivatives, R'.jetOrder, R'.taylorOrder)
  have mem : x ∈ data := mem_ordersBelowData below
  exact mono (bound x) _ (U x) _ R' (Finset.le_sup mem) (fun _ hx => mem_iInter₂.mp hx x mem)
    (holds x R' keeps rfl fun j hj => (small j hj).trans (Finset.inf'_le _ mem))

/-- The asked angular bounds with a room chosen for each set of words and
orders. The angle may decrease while that room stays inside the larger box. -/
def TargetAngularRoomsAskedByClass (C : PacketCore Tag F n b) (datum : PacketData C)
    (continuation : RoomComplexPathSupply C datum) (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request → GapTransitionsAtBands request →
    ∀ asked : Finset (List (ComplexDerivativeSlot (n + k))), ∃ J : ℕ,
    ∀ words : PacketRequest m n k b, KeepsLabels request words → words.derivatives ⊆ asked →
      J ≤ words.jetOrder → J ≤ words.taylorOrder →
    ∃ (room : Set (ComplexSpace n)) (bound : ℕ) (ceiling : Fin m → ℝ),
      IsOpen room ∧ complexify b ∈ room ∧ (∀ j, 0 < ceiling j) ∧
      ∀ request' : PacketRequest m n k b, words.SameBeforeCeiling request' →
        (∀ j ∈ request'.retainedJoins, request'.maximumJoinEpsilon j ≤ ceiling j) →
        ∃ (demand prepared : PacketRequest m n k b) (cut : CleanupTruncations C request'),
          room ⊆ (datum.plan prepared).working.ordinary.larger ∧
          (datum.plan prepared).working.jetOrder ≤ bound ∧ (datum.plan prepared).working.taylorOrder ≤ bound ∧
          (∀ j ∈ request'.retainedJoins,
            request'.maximumJoinEpsilon j / 4 ≤ (datum.plan prepared).working.maximumJoinEpsilon j) ∧
          TargetAngularAnswerAsked C datum continuation mark request' demand prepared cut

/-- Each finite bound of orders needs rooms for only finitely many classes. -/
theorem TargetAngularRoomsAskedByClass.upTo {C : PacketCore Tag F n b} {datum : PacketData C}
    {continuation : RoomComplexPathSupply C datum} {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (asked : TargetAngularRoomsAskedByClass C datum continuation mark) :
    TargetAngularRoomsUpTo C datum continuation mark := by
  classical
  intro request germ T
  obtain ⟨J, more⟩ := asked request.withBandGapTransitions germ (withBandGapTransitions_gaps request)
    (Hilbert16.OrdinaryPacketPackages.wordsUpTo (n := n) (k := k) T)
  let Φ : ℕ → Set (ComplexSpace n) → PacketRequest m n k b → Prop := fun bound room R' => R'.OrdersBelow T →
    ∃ (demand prepared : PacketRequest m n k b) (cut : CleanupTruncations C R'),
      room ⊆ (datum.plan prepared).working.ordinary.larger ∧
        (datum.plan prepared).working.WorkingBelow R' bound ∧
        TargetAngularAnswerAll C datum continuation mark R' demand prepared cut
  have mono : ∀ a a' U U' R', a ≤ a' → U' ⊆ U → Φ a U R' → Φ a' U' R' := by
    intro a a' U U' R' le sub h below
    obtain ⟨demand, prepared, cut, fit, working, answer⟩ := h below
    exact ⟨demand, prepared, cut, sub.trans fit, working.mono le, answer⟩
  have ceilings : ∀ words : PacketRequest m n k b, KeepsLabels request words →
      ∃ (room : Set (ComplexSpace n)) (bound : ℕ) (ceiling : Fin m → ℝ),
        IsOpen room ∧ complexify b ∈ room ∧ (∀ j, 0 < ceiling j) ∧
        ∀ R' : PacketRequest m n k b, words.SameBeforeCeiling R' →
          (∀ j ∈ R'.retainedJoins, R'.maximumJoinEpsilon j ≤ ceiling j) → Φ bound room R' := by
    intro words keeps
    by_cases low : words.OrdersBelow T
    · have inside : (words.raisedWithGaps J).derivatives ⊆ Hilbert16.OrdinaryPacketPackages.wordsUpTo T :=
        fun word hw => Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mpr (low.2.2 word hw)
      obtain ⟨room, bound, ceiling, opened, contains, positive, answer⟩ :=
        more (words.raisedWithGaps J) (keeps.raisedWithGaps J) inside (le_max_left _ _) (le_max_left _ _)
      refine ⟨room, bound, ceiling, opened, contains, positive, fun R' same small _ => ?_⟩
      obtain ⟨demand, prepared, cut, fit, jet, taylor, quarter, held⟩ :=
        answer (R'.raisedWithGaps J) (same.raisedWithGaps J) small
      have reads := held.of_refines (R'.refines_raisedWithGaps J) (R'.transitions_raisedWithGaps J)
      exact ⟨demand, prepared, _, fit, ⟨jet, taylor, reads.refines.exceptAngles.backstep, quarter⟩, reads⟩
    · refine ⟨univ, 0, fun _ => 1, isOpen_univ, mem_univ _, fun _ => one_pos, fun R' same _ below => absurd ?_ low⟩
      refine ⟨?_, ?_, fun word hw => below.2.2 word ?_⟩
      · rw [← same.jetOrder]
        exact below.1
      · rw [← same.taylorOrder]
        exact below.2.1
      · rw [same.derivatives]
        exact hw
  obtain ⟨room, bound, ceiling, opened, contains, positive, held⟩ := ceiling_room_upTo Φ mono ceilings T
  exact ⟨room, opened, contains, bound, ceiling, positive, fun R' keeps below small _ => held R' keeps below small below⟩

/-- If the asked estimates already give one room for all classes, use that room
for each class. -/
theorem TargetAngularRoomsAsked.byClass {C : PacketCore Tag F n b} {datum : PacketData C}
    {continuation : RoomComplexPathSupply C datum} {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (asked : TargetAngularRoomsAsked C datum continuation mark) :
    TargetAngularRoomsAskedByClass C datum continuation mark := by
  intro request germ gaps words
  obtain ⟨J, room, opened, contains, more⟩ := asked request germ gaps words
  refine ⟨J, fun R keeps inside jet taylor => ?_⟩
  obtain ⟨bound, ceiling, positive, answer⟩ := more R keeps inside jet taylor
  exact ⟨room, bound, ceiling, opened, contains, positive, answer⟩

#print axioms ceiling_room_upTo
#print axioms TargetAngularRoomsAskedByClass
#print axioms TargetAngularRoomsAskedByClass.upTo

end Hilbert16.CleanRoom
