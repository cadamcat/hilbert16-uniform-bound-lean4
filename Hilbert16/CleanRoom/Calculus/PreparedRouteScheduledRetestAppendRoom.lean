import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestNarrowChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSuffixRoom
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Root
/-! # Appending a matched continuation along the common analytic room -/

set_option autoImplicit false

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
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

/-- A new suffix may move the old ordinary coordinates at the selected
test, while keeping its independent free values. The previous position
germ extends throughout the common real product before composition.
Source: `04-calculus.tex:1121–1133`; `05-elimination.tex:254–269,410–435`. -/
theorem positionMatch_append_in_room
    {U : ScheduledPreparedPosition source (E.n + E.k)} {V : ScheduledPreparedPosition source (D.n + D.k)}
    (prior : p.PositionMatch before U V compare) (insertion : p.sameInsertion out)
    (old : U ∈ E.path) (new : V ∈ D.path) (common : p.SameStage before (compare E D p))
    (clock : ∀ᶠ a in atTop, before (newClock a) = oldClock (after a))
    (current : ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (D'.anchors.point a),
      p.project (newMap x) = oldMap (out.project x))
    (continuous : ∀ᶠ a in atTop, ContinuousAt newMap (D'.anchors.point a))
    (ordinary : Tendsto (fun a => D.field.ordinaryInput (newMap (D'.anchors.point a))) atTop (𝓝 D.b))
    (free : ∀ᶠ a in atTop, D.field.freeInput (newMap (D'.anchors.point a)) =
      D.field.freeInput (D.anchors.point (newClock a))) :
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
  · obtain ⟨r, hr, room⟩ := common.common
    have readRoom := p.position_read_on_common_box g old new hr room read
    have near := ordinary.eventually (ball_mem_nhds _ hr)
    have ordCont : Continuous (D.field.ordinaryInput) :=
      continuous_pi fun i => continuous_apply (Fin.castAdd D.k i)
    have freeCont : Continuous (D.field.freeInput) :=
      continuous_pi fun i => continuous_apply (Fin.natAdd D.n i)
    filter_upwards [newStrict.tendsto_atTop.eventually readRoom, current, continuous, near, free]
      with a oldRead now go close fixed
    obtain ⟨ε, hε, exactReading⟩ := oldRead
    have closeFree : D.field.freeInput (newMap (D'.anchors.point a)) ∈
        ball (D.field.freeInput (D.anchors.point (newClock a))) ε := by rw [fixed]; exact mem_ball_self hε
    have ordHere := ((ordCont.continuousAt).comp go).eventually (isOpen_ball.mem_nhds close)
    have freeHere := ((freeCont.continuousAt).comp go).eventually (isOpen_ball.mem_nhds closeFree)
    filter_upwards [ordHere, freeHere, now] with x hx hw eq
    exact (exactReading (newMap x) (mem_ball.mp hx) (mem_ball.mp hw)).trans (congrArg U.input eq)

private theorem forall₂_snoc {X V : Type*} {rel : X → V → Prop}
    {xs : List X} {ys : List V} {x : X} {y : V}
    (each : List.Forall₂ rel xs ys) (last : rel x y) :
    List.Forall₂ rel (xs ++ [x]) (ys ++ [y]) := by
  induction each with
  | nil => exact List.Forall₂.cons last List.Forall₂.nil
  | cons h _ ih => exact List.Forall₂.cons h ih

/-- Matched local maps extend chronology when the new reference
stays within the preceding common room. The optional initial
selection is retained.
Source: `04-calculus.tex:1107–1137`; `05-elimination.tex:254–269,410–435`. -/
theorem chronological_append_in_room
    (prior : p.Chronological before compare) (stage : out.SameStage after (compare E' D' out))
    (insertion : p.sameInsertion out) (oldInstruction newInstruction : Instruction)
    (oldPath : E'.path = ScheduledPreparedPosition.append E E.path oldInstruction oldMap oldClock oldStrict)
    (newPath : D'.path = ScheduledPreparedPosition.append D D.path newInstruction newMap newClock newStrict)
    (matched : p.step oldInstruction newInstruction)
    (clock : ∀ᶠ a in atTop, before (newClock a) = oldClock (after a))
    (current : ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (D'.anchors.point a),
      p.project (newMap x) = oldMap (out.project x))
    (continuous : ∀ᶠ a in atTop, ContinuousAt newMap (D'.anchors.point a))
    (ordinary : Tendsto (fun a => D.field.ordinaryInput (newMap (D'.anchors.point a))) atTop (𝓝 D.b))
    (free : ∀ᶠ a in atTop, D.field.freeInput (newMap (D'.anchors.point a)) =
      D.field.freeInput (D.anchors.point (newClock a))) :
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
      obtain ⟨length, each⟩ := List.forall₂_iff_get.mp matchedSteps
      apply List.forall₂_iff_get.mpr
      refine ⟨length, fun j hu hv => ?_⟩
      exact p.positionMatch_append_in_room out oldMap newMap oldStrict newStrict (each j hu hv) insertion
        (List.get_mem _ _) (List.mem_of_mem_drop (List.get_mem _ _)) prior.1 clock current continuous ordinary free
    · exact ⟨p, before, prior.1,
        ⟨insertion.1.symm, insertion.2.1.symm, prior.2.1, insertion.2.2.2.symm⟩,
        matched, clock, prior.earlier, current⟩

#print axioms positionMatch_append_in_room
#print axioms chronological_append_in_room

end Hilbert16.CleanRoom.ScheduledPreparedRetention
