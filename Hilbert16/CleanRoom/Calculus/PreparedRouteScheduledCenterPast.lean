import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterInterval
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierUncut
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixIterated
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReferenceLine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestIdentity
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleEquation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.EliminationCharts.SegmentTaylor
/-! # The transverse position retained by a lower calculation -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {b : Space n} {u : Space 1}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d + 1)} {p l : ℕ} {C : ScheduledEvenCenter H i p l}
  {E : ScheduledPreparedEndpoint source} (V : C.VisibleCall)

theorem line_hit (a : ℕ) :
    coordinateLine (Fin.castAdd k (Fin.last n)) (V.line.center a) 1 (V.line.step a) =
      V.ambient.endpoint.anchors.point a := by
  let t := C.center.step.clock (V.selected a)
  have old : V.ambient.endpoint.anchors.point a = B.point (C.clock (V.selected a)) :=
    (C.center.read.storedMap.exact_hit t).trans (C.sum.storedMap.exact_hit _)
  have hit : coordinateLine (Fin.castAdd k (Fin.last n)) (V.line.center a) 1 (V.line.step a) =
      B.point (V.line.clock a) := V.line.actual a
  exact hit.trans ((congrArg B.point (congrFun V.clock a)).trans old.symm)

/-- A lower calculation remembers the position just before imposing
the center equation. Its suffix projects to the prescribed center
points. The independent readings at the position are kept as germs
on a neighborhood of the selected samples.
Source: `05-elimination.tex:233–269,387–400,731–767`. -/
structure Past (V : C.VisibleCall) (E : ScheduledPreparedEndpoint source) where
  position : ScheduledPreparedPosition source (E.n + E.k)
  member : position ∈ E.path
  paired : ScheduledPreparedRetention C.center.ambient.endpoint position.before
  clock : ℕ → ℕ
  strict : StrictMono clock
  indices : E.chain.index = V.ambient.index ∘ clock
  center : ∀ a, paired.project (position.input (E.anchors.point a)) = V.line.center (clock a)
  readings : ∀ᶠ x in position.before.sourceFilter, ∀ᶠ y in 𝓝 x, paired.AtPoint y
  transverse : ScheduledTransverse position.before (paired.slot V.widthSlot)
  solved : singleEquation position.instruction (paired.slot V.widthSlot)
  passive : paired.Passive
  history : ScheduledPreparedRetention.Iterated C.center.ambient.endpoint paired

/-- The selected center graph itself has the required earlier
position. Its input at that position is the physical center. -/
theorem initial_past (uncut : H.endpoint.NoCut) :
    ∃ R : V.Past V.lower, R.clock = id ∧
      R.paired.project ∘ R.position.input = C.center.input ∧
      R.position.before.path.length = C.center.ambient.endpoint.path.length := by
  let q : ScheduledPreparedPosition source (n + k) :=
    ⟨C.center.ambient.endpoint, .solve b u (fun _ : Fin 1 => Fin.last (d + 1 + 1)), C.center.input,
      C.center.step.clock ∘ V.selected, C.center.step.strict.comp V.strict⟩
  have mem : q ∈ V.lower.path := by
    refine List.mem_append_left _ (List.mem_map.mpr ?_)
    exact ⟨⟨C.center.ambient.endpoint, .solve b u (fun _ : Fin 1 => Fin.last (d + 1 + 1)), C.center.input,
      C.center.step.clock, C.center.step.strict⟩, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
  let g := ScheduledPreparedRetention.identity C.center.ambient.endpoint
  have old : C.center.ambient.endpoint.NoCut :=
    V.lower.chain.earlier_uncut (V.lower_uncut uncut) q mem
  refine ⟨⟨q, mem, g, id, strictMono_id, rfl, ?_, g.source_readings
    (ScheduledPreparedRetention.identity_sameStage _) old old, ?_, ⟨n, b, u, rfl⟩, ?_, .start⟩, rfl, ?_, rfl⟩
  · intro a
    have same : g.project (C.centerInput (V.selected a)) = C.centerInput (V.selected a) :=
      Fin.append_castAdd_natAdd
    exact same.trans (congrFun V.center a).symm
  · exact ScheduledTransverse.of_regular C.center.ambient C.center.regular
  · refine ⟨fun i => ?_, fun j h => (h ⟨j, rfl⟩).elim⟩
    rw [Nat.sub_self, Nat.zero_add]
    rfl
  · exact funext fun _ => Fin.append_castAdd_natAdd

#print axioms line_hit
#print axioms initial_past

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall
