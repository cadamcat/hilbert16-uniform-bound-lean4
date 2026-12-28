import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.MatchingPrefixCuts
import Hilbert16.CleanRoom.Calculus.NativePreparedSolvedAnswerAssembly
import Hilbert16.CleanRoom.Calculus.PreparedCentralWorkingBuilder
import Hilbert16.CleanRoom.Calculus.PreparedFittedSolvedAnswer
import Hilbert16.CleanRoom.Calculus.PreparedTrialSourceFloor
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledFullLater
import Hilbert16.CleanRoom.Calculus.ScheduledInternalItems
import Hilbert16.CleanRoom.Calculus.ScheduledListReservations
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedEntry
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReply
import Hilbert16.CleanRoom.Calculus.ScheduledRequestTransfer
import Hilbert16.CleanRoom.Calculus.ScheduledTrialInitial
import Hilbert16.CleanRoom.Calculus.ScheduledTrialLater
import Hilbert16.CleanRoom.Calculus.ScheduledUniformFloors
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedLater
import Hilbert16.CleanRoom.Calculus.SolvedRootRepresentative
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The measured continuation at the retained joins

The old request preserves the items of the held domains, including
the entering prefixes of the children. Before selecting the old
working answer, take one minimum over the finite range of orders
and one ordinary neighbourhood for that range.
Source: `03-separation.tex:91–112,142–147,191–205`,
`04-calculus.tex:34–77,223–241,795–869,943–996,1011–1087`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.ReserveDraft

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {weight : ℝ} {K : PacketCore Tag F (n + q) (Fin.append b u)}
  {cut : PacketRestriction S.context K} {old : Fin v → FrameAtom K}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  {Xw : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P}
  {Gx : SheetGraph Xw L weight} {D : PreparedListAnswerData (V.restrict cut) old g}
  {C' : PacketCore Gx.graph.Lift F n b} {V' : ServedChart C'} {X : SolvedMembers Gx.graph old C'}
  {growth : Fin v → PacketRequest m n k b → ℝ} {kept : KeptItems m v}

local notation "Answer" => ScheduledFittedSelection D X V' growth kept
local notation "data" => scheduledSolvedAnswerData D X V' growth kept
local notation "atoms" => SolvedMembers.atom (X.withOperandRoot true) (solvedLists (X.withOperandRoot true) kept)

theorem heldTrialInput (a : Answer) {part : Set (Fin v)} (on : part ⊆ a.2.part)
    (preserve : a.2.working.controls.retainedJoins ≠ ∅ → kept.PreservesEntry k b)
    {R₀ R : ListRequest m n k v b} (same : ∀ e ∈ part, R.items e = R₀.items e)
    (itemGuard : ∀ e ∈ part, HeldItemsCovered (a.2.working.member e) (R.member e))
    (entries : ∀ e ∈ part, HeldEntryPrefixes (a.2.working.member e) (R.member e))
    {need : Fin v → PacketRequest m (n + q) k (Fin.append b u)}
    (holds : ∀ x, kept.Holds (fun e => closeChildren (atoms e).core (R₀.items e)) part x (need x)) :
    ∀ x, let old := (D.working a.2.old).member x
         let next := kept.laterItems (D.working a.2.old) (fun e => closeChildren (atoms e).core (R₀.items e)) part need x
         HeldItemsCovered old next ∧ HeldEntryPrefixes old next := by
  have heldInput (e) (he : e ∈ part) : HeldItemsCovered (a.2.working.member e) (R₀.items e) := by
    rw [← same e he]
    have h := itemGuard e he
    exact ⟨h.labels, h.uses, h.normalizations, h.transitions, h.earlierTransitions⟩
  have prefixInput (e) (he : e ∈ part) : HeldEntryPrefixes (a.2.working.member e) (R₀.items e) := by
    rw [← same e he]
    exact entries e he
  intro x old next
  by_cases free : a.2.working.controls.retainedJoins = ∅
  · exact ⟨HeldItemsCovered.of_joinless (a.2.joins.trans free), HeldEntryPrefixes.of_joinless (a.2.joins.trans free)⟩
  · exact a.2.toRootSolvedAnswerPlanFor.heldRequest (preserve free) on heldInput prefixInput holds x

#print axioms heldTrialInput

set_option maxHeartbeats 5500000 in
theorem ScheduledTrialBuilder.bounded (build : ScheduledTrialBuilder D Gx X V' growth kept)
    (measured : D.UniformFloors) (a : Answer) (part : Set (Fin v)) (some : part.Nonempty)
    (on : part ⊆ a.2.part) (preserve : a.2.working.controls.retainedJoins ≠ ∅ → kept.PreservesEntry k b)
    (R₀ : ListRequest m n k v b) :
    ∃ (bound : ℕ) (floor : ℝ) (positive : 0 < floor) (zone : Set (ComplexSpace n)) (upper : Fin m → ℝ),
      IsOpen zone ∧ Blueprint.complexify b ∈ zone ∧ (∀ j, 0 < upper j) ∧
      ∀ R : ListRequest m n k v b, R.controls.retainedJoins = R₀.controls.retainedJoins →
        (∀ e ∈ part, R.items e = R₀.items e) →
        (∀ e ∈ part, LaterRequestExtension (a.2.working.member e) (R.member e)) →
        (∀ e ∈ part, HeldItemsCovered (a.2.working.member e) (R.member e)) →
        (∀ e ∈ part, HeldEntryPrefixes (a.2.working.member e) (R.member e)) →
        (∀ j ∈ (D.working a.2.old).controls.retainedJoins,
          (D.working a.2.old).controls.maximumJoinEpsilon j ≤ upper j) →
        ((∀ e ∈ part, OrdinaryRoomFits (atoms e).core
          ((a.2.working.member e).withRoom R.controls.ordinary) (R.member e)) →
          closure R.controls.ordinary.larger ⊆ zone) →
        ∃ next : Answer, (data).FittedLater a part R next ∧ (data).FullFloor next part floor positive ∧
          next.2.working.controls.jetOrder ≤ max R.controls.jetOrder bound ∧
          next.2.working.controls.taylorOrder ≤ max R.controls.taylorOrder bound := by
  classical
  let items (e : Fin v) := closeChildren (atoms e).core (R₀.items e)
  obtain ⟨need, level, powers, holds, atControls⟩ := build part some items
  let O := (D.working a.2.old).controls
  let asks : ListRequest m (n + q) k v (Fin.append b u) :=
    ⟨{ O with retainedJoins := R₀.controls.retainedJoins },
      kept.laterItems (D.working a.2.old) items part need⟩
  let oldOrder := max (max O.jetOrder level) (max O.taylorOrder level)
  obtain ⟨B, r, pos, select⟩ :=
    measured.laterAtCap a.2.old univ (some.mono (subset_univ _)) a.2.on asks oldOrder
  obtain ⟨cap, readOrder, cap0, _, floor, positive, prepare⟩ :=
    atControls ⟨r, pos, V.power, V.room, le_rfl⟩
  let keys := Finset.range (B + 1)
  have present : keys.Nonempty := ⟨B, Finset.mem_range.mpr (Nat.lt_succ_self _)⟩
  let upper (j : Fin m) := keys.inf' present (fun i => cap i j)
  have low (j : Fin m) : 0 < upper j := (Finset.lt_inf'_iff present).mpr fun i _ => cap0 i j
  refine ⟨readOrder B, floor, positive, (prepare B).choose, upper, (prepare B).choose_spec.1,
    (prepare B).choose_spec.2.1, low, fun R joins same advance itemGuard entries held covers => ?_⟩
  have guarded := heldTrialInput a on preserve same itemGuard entries holds
  have later := settleScheduledTrial a part some on R advance items (fun e he => by simp only [items, same e he])
    need level powers holds cap readOrder r pos floor positive (fun _ => True) ∅ univ (fun _ _ _ _ => trivial) prepare B
  obtain ⟨next, fitted, paid, bounds, _⟩ := later fun ask keptJoins demand j t prev => by
    obtain ⟨x, selected, precision, angles, orders⟩ :=
      select upper low ask (keptJoins.trans joins) (fun x _ => congrFun demand x)
        (j.trans (le_max_left _ _)) (t.trans (le_max_right _ _)) prev
        (fun x _ => by
          change HeldItemsCovered _ (ask.controls.withItems (ask.items x))
          rw [demand]
          exact (guarded x).1.reitem ask.controls)
        (fun x _ => by
          change HeldEntryPrefixes _ (ask.controls.withItems (ask.items x))
          rw [demand]
          exact fun j hj => (guarded x).2 j hj) held
    have key : max (D.working x).controls.jetOrder (D.working x).controls.taylorOrder ∈ keys :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (max_le orders.1.1 orders.1.2))
    exact ⟨x, selected, precision, ⟨fun i => (angles i).trans (Finset.inf'_le _ key), covers⟩, orders⟩
  exact ⟨next, fitted, paid, bounds⟩

#print axioms ScheduledTrialBuilder.bounded

end Hilbert16.CleanRoom.Series
