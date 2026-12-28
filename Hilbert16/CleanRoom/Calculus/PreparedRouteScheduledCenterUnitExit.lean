import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterRatio
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterOutput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReady
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRepresents
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRequest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterSumBound
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterUnit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # The visible unit exit on an arbitrary active chart -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past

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
  {E : ScheduledPreparedEndpoint source} {V : C.VisibleCall} (R : V.Past E)

open Hilbert16.FlagSequences ScheduledComparedLift


namespace Request

variable {R} {j : Fin (E.d+1)} (h : R.Request j (values V))

include h in
theorem value_ready :
    ∃ (q : ℕ) (S : Rows V q) (N : ℕ), R.Ready S (fun a => |scheduledSamples E j a|) N := by
  obtain ⟨q, S, N, ready⟩ := h.ready
  exact ⟨q, S, N, ready.congr (h.samples.mono fun _ eq => congrArg (fun r : ℝ => |r|) eq.symm)⟩

include h in
/-- The visible unit exit preserves the actual physical inverse
and the marked occurrence on its own independent product.
Source: `05-elimination.tex:627–635,687–705,790–816`. -/
theorem unit (formation : ScheduledPreparedFormationOn source) (G : ScheduledLeading E j)
    (nz : G.germ E.b ≠ 0) : Nonempty R.Output := by
  obtain ⟨q, S, N, ready⟩ := h.ready
  have positive := (scheduled_center_unit (D := E) formation j G.exponent 1 one_pos
    G.first G.analytic (G.coefficient true) nz h.small).1
  have same : (values V ∘ R.clock) =ᶠ[atTop] fun a => |R.centerSum (E.anchors.point a)| := by
    refine Eventually.of_forall fun a => ?_
    exact congrArg (fun t : ℝ => |t|) (R.center_sum_hit a).symm
  refine ⟨⟨h.graph, h.uncut, h.family, h.degree, G.exponent, positive, G.germ E.b,
    nz, ?_, q, N, R.ready_condition S h.uncut (ready.congr same)⟩⟩
  refine (G.limit formation h.uncut).congr' ?_
  filter_upwards [h.represents] with x hx
  rw [hx]

end Request

#print axioms Request.value_ready
#print axioms Request.unit

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
