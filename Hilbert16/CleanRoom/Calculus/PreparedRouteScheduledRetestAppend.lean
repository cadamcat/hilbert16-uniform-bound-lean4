import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestNarrowChronology
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Root
/-! # Appending a selected matched continuation -/

set_option autoImplicit false

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {E D E' D' : ScheduledPreparedEndpoint source}
  (p : ScheduledPreparedRetention E D) (out : ScheduledPreparedRetention E' D')

variable {before after oldClock newClock : ℕ → ℕ} {compare : SlotComparison source}
  (oldMap : Space (E'.n + E'.k) → Space (E.n + E.k))
  (newMap : Space (D'.n + D'.k) → Space (D.n + D.k))
  (oldStrict : StrictMono oldClock) (newStrict : StrictMono newClock)

/-- A pair of earlier positions is read through the selected suffix
maps when those maps take the new reference to its selected old one.
Source: `04-calculus.tex:1107–1137`; `05-elimination.tex:254–269,410–435`. -/
theorem positionMatch_append_at_hits
    {U : ScheduledPreparedPosition source (E.n + E.k)} {V : ScheduledPreparedPosition source (D.n + D.k)}
    (prior : p.PositionMatch before U V compare) (insertion : p.sameInsertion out)
    (clock : ∀ᶠ a in atTop, before (newClock a) = oldClock (after a))
    (current : ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (D'.anchors.point a),
      p.project (newMap x) = oldMap (out.project x))
    (newTends : ∀ᶠ a in atTop, Tendsto newMap (𝓝 (D'.anchors.point a)) (𝓝 (D.anchors.point (newClock a)))) :
    out.PositionMatch after
      ⟨U.before, U.instruction, U.input ∘ oldMap, U.index ∘ oldClock, U.strict.comp oldStrict⟩
      ⟨V.before, V.instruction, V.input ∘ newMap, V.index ∘ newClock, V.strict.comp newStrict⟩ compare := by
  obtain ⟨g, seq, stage, names, step, priorClock, deep, read⟩ := prior
  refine ⟨g, seq, stage, ⟨names.1.trans insertion.1.symm, names.2.1.trans insertion.2.1.symm,
    names.2.2.1, names.2.2.2.trans insertion.2.2.2.symm⟩, step, ?_, deep, ?_⟩
  · filter_upwards [newStrict.tendsto_atTop.eventually priorClock, clock] with a equal indices
    change seq (V.index (newClock a)) = U.index (oldClock (after a))
    rw [← indices]
    exact equal
  · filter_upwards [newStrict.tendsto_atTop.eventually read, current, newTends] with a oldRead now go
    filter_upwards [go.eventually oldRead, now] with x first second
    exact first.trans (congrArg U.input second)

private theorem forall₂_snoc {X V : Type*} {rel : X → V → Prop}
    {xs : List X} {ys : List V} {x : X} {y : V}
    (each : List.Forall₂ rel xs ys) (last : rel x y) :
    List.Forall₂ rel (xs ++ [x]) (ys ++ [y]) := by
  induction each with
  | nil => exact List.Forall₂.cons last List.Forall₂.nil
  | cons h _ ih => exact List.Forall₂.cons h ih

/-- A matched position with an exact selected anchor map extends the
chronological receipt, with the original optional first selection.
Source: `04-calculus.tex:1107–1137`; `05-elimination.tex:254–269,410–435`. -/
theorem chronological_append_at_hits
    (prior : p.Chronological before compare) (stage : out.SameStage after (compare E' D' out))
    (insertion : p.sameInsertion out) (oldInstruction newInstruction : Instruction)
    (oldPath : E'.path = ScheduledPreparedPosition.append E E.path oldInstruction oldMap oldClock oldStrict)
    (newPath : D'.path = ScheduledPreparedPosition.append D D.path newInstruction newMap newClock newStrict)
    (matched : p.step oldInstruction newInstruction)
    (clock : ∀ᶠ a in atTop, before (newClock a) = oldClock (after a))
    (current : ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (D'.anchors.point a),
      p.project (newMap x) = oldMap (out.project x))
    (newTends : ∀ᶠ a in atTop, Tendsto newMap (𝓝 (D'.anchors.point a)) (𝓝 (D.anchors.point (newClock a)))) :
    out.Chronological after compare := by
  obtain ⟨skip, bound, selected, matchedSteps⟩ := prior.2.2
  refine ⟨stage, insertion.2.2.1, skip, bound, ?_, ?_⟩
  · intro hs
    change (D'.path.map ScheduledPreparedPosition.instruction)[0]? = some .select
    rw [newPath]
    exact ScheduledPreparedPosition.append_preserves_leading_selection (selected hs)
  · rw [oldPath, newPath, ScheduledPreparedPosition.drop_leading_selection_append bound selected]
    unfold ScheduledPreparedPosition.append
    apply forall₂_snoc
    · apply List.forall₂_map_left_iff.mpr
      apply List.forall₂_map_right_iff.mpr
      exact matchedSteps.imp fun _ _ h =>
        p.positionMatch_append_at_hits out oldMap newMap oldStrict newStrict h insertion clock current newTends
    · exact ⟨p, before, prior.1,
        ⟨insertion.1.symm, insertion.2.1.symm, prior.2.1, insertion.2.2.2.symm⟩,
        matched, clock, prior.earlier, current⟩

#print axioms positionMatch_append_at_hits
#print axioms chronological_append_at_hits

end Hilbert16.CleanRoom.ScheduledPreparedRetention
