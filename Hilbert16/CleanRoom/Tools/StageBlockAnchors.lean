import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AmbientProjection
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Calculus.RetestFreeCorrectionCase
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.EmptyRecords
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.FixedRegularReplay
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.StageAddedInputs
import Hilbert16.CleanRoom.Tools.StageBlock
/-! # The retained anchors of a block between two stages

Let a block `Q` of a retest run between the stages `W` and `W'` of two
earlier charts `Y` and `U`, with the stage map of `W'` compared with the
map of `U` back to `Y` near the anchors. If the old map carries the
anchors of `U` to the anchors of `Y`, the new map carries the anchors of
`W'` to those of `W` in every retained coordinate. The two clocks agree
because both read the same original index, which determines a step of a
history. The added coordinates are not compared by a retest; they are
supplied separately.
Source: `04-calculus.tex:1121–1137`, `05-elimination.tex:35–58,254–262`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The clock of a start is strictly increasing. -/
theorem Retention.Starts.clock_strictMono {X J : Endpoint source} {p : Retention X J} {s : ℕ → ℕ}
    (start : p.Starts s) : StrictMono s := by
  rcases start with ⟨_,_,rfl⟩ | ⟨chron,_⟩
  · exact strictMono_id
  · exact chron.1.1

/-- The anchors of a start lie in the old free room. -/
theorem Retention.Starts.freeAdmitted_anchors {X J : Endpoint source} {p : Retention X J} {s : ℕ → ℕ}
    (start : p.Starts s) : ∀ᶠ a in atTop, p.FreeAdmitted (J.anchors.point a) := by
  filter_upwards [start.project_anchors] with a ha
  unfold Retention.FreeAdmitted
  rw [ha]
  exact ((X.field.core.real_domain_product _).mp (X.anchors.admissible _)).2

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A block between two stages keeps the retained part of the anchors
when the old map between the charts keeps the anchors. -/
theorem Segment.retained_anchorsKept {Y U W W' : Endpoint source} (hY : Y.Earlier U)
    (Q : Segment Y W W') (g : Retention U W') {s : ℕ → ℕ} (start : g.Starts s)
    (kept : Y.AnchorsKept U hY)
    (maps : g.AlongFree (fun x => Q.retention.project (W.inputAt W' Q.earlier x) =
      Y.inputAt U hY (g.project x))) :
    ∀ᶠ a in atTop, Q.retention.project (W.inputAt W' Q.earlier (W'.anchors.point a)) =
      Q.retention.project (W.anchors.point (W.indexAt W' Q.earlier a)) := by
  have tend := (Endpoint.indexAt_strictMono Q.earlier).tendsto_atTop
  have hitsQ := tend.eventually Q.initial.project_anchors
  have keptU := start.clock_strictMono.tendsto_atTop.eventually kept
  filter_upwards [maps W'.anchors,start.freeAdmitted_anchors,start.project_anchors,Q.reference_clock,
    start.reference_clock,hitsQ,keptU] with a cmp adm hg cq cg hq hk
  have clock : Q.clock (W.indexAt W' Q.earlier a) = Y.indexAt U hY (s a) := by
    apply Y.history.strict.injective
    change Y.index (Q.index a) = Y.index (Y.indexAt U hY (s a))
    rw [cq,cg]
    exact congrFun hY.index_eq (s a)
  calc Q.retention.project (W.inputAt W' Q.earlier (W'.anchors.point a))
      = Y.inputAt U hY (g.project (W'.anchors.point a)) := (cmp adm).self_of_nhds
    _ = Y.inputAt U hY (U.anchors.point (s a)) := by rw [hg]
    _ = Y.anchors.point (Y.indexAt U hY (s a)) := hk
    _ = Y.anchors.point (Q.clock (W.indexAt W' Q.earlier a)) := by rw [clock]
    _ = Q.retention.project (W.anchors.point (W.indexAt W' Q.earlier a)) := hq.symm

/-- A block keeps the anchors when it keeps their retained part and their
added coordinates. -/
theorem Segment.anchorsKept_of_retained {Y W W' : Endpoint source} (Q : Segment Y W W')
    (retained : ∀ᶠ a in atTop, Q.retention.project (W.inputAt W' Q.earlier (W'.anchors.point a)) =
      Q.retention.project (W.anchors.point (W.indexAt W' Q.earlier a)))
    (added : ∀ᶠ a in atTop, ∀ i, i ∉ Set.range Q.retention.ordinary →
      W.inputAt W' Q.earlier (W'.anchors.point a) (Fin.castAdd W.k i) =
        W.anchors.point (W.indexAt W' Q.earlier a) (Fin.castAdd W.k i))
    (addedFree : ∀ᶠ a in atTop, ∀ i, i ∉ Set.range Q.retention.free →
      W.inputAt W' Q.earlier (W'.anchors.point a) (Fin.natAdd W.n i) =
        W.anchors.point (W.indexAt W' Q.earlier a) (Fin.natAdd W.n i)) :
    W.AnchorsKept W' Q.earlier := by
  unfold Endpoint.AnchorsKept
  filter_upwards [retained,added,addedFree] with a r o f
  exact Q.retention.eq_of_project_eq r o f

/-- A block between two stages keeps the anchors when the old map between
the charts keeps them and the added inputs pass between the stages. -/
theorem Segment.anchorsKept_of_passes {Y U W W' : Endpoint source} (hY : Y.Earlier U)
    (Q : Segment Y W W') (g : Retention U W') {s : ℕ → ℕ} (start : g.Starts s)
    (kept : Y.AnchorsKept U hY)
    (maps : g.AlongFree (fun x => Q.retention.project (W.inputAt W' Q.earlier x) =
      Y.inputAt U hY (g.project x)))
    (pass : W.PassesAdded W' Q.earlier (W.n - Y.n) Q.retention.freshFree) (size : W.n - Y.n ≤ W'.n)
    (passive : Q.retention.Passive) : W.AnchorsKept W' Q.earlier := by
  obtain ⟨ord,fr⟩ := pass.added Q.retention passive size
  exact Q.anchorsKept_of_retained (Q.retained_anchorsKept hY g start kept maps)
    (Eventually.of_forall (ord ·)) (Eventually.of_forall (fr ·))

#print axioms Retention.Starts.clock_strictMono
#print axioms Retention.Starts.freeAdmitted_anchors
#print axioms Segment.retained_anchorsKept
#print axioms Segment.anchorsKept_of_retained
#print axioms Segment.anchorsKept_of_passes

end Hilbert16.CleanRoom
