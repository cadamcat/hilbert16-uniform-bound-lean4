import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCalibratedPromotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionScales
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLowerBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleActive
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleExits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleOrigin
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleValues
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthGraph
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Threshold
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The initial estimate before the first active change -/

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


variable {q : ℕ} (X : ScheduledActiveRows V.lower q)

theorem initial_ready (uncut : H.endpoint.NoCut) :
    ∃ Q : V.Past V.lower, Q.clock = id ∧ ∀ ρ : ℕ → ℝ, (∀ᶠ a in atTop, 0 < ρ a) →
      Q.PaidIn ρ ∧ (Q.square (initialRows X) X.vary X.unit X.frozen).Conditioned ρ 0 := by
  obtain ⟨Q, clock, paid, equal⟩ := initial_square X uncut
  refine ⟨Q, clock, ?_⟩
  intro ρ pos
  constructor
  · refine ⟨0, 0, paid _, ?_⟩
    filter_upwards with a
    simp [monomialValue]
  · refine ⟨1, one_pos, ?_⟩
    filter_upwards [pos] with a ha
    rw [equal a, ContinuousLinearMap.inverse_id, pow_zero, inv_one, mul_one]
    exact ⟨ha, ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩, ContinuousLinearMap.norm_id_le⟩

/-- A transverse visible scalar on the center chart produces
a lower square with the inverse and the reciprocal bounds at
the original value. This includes an ordinary input promoted
to a free coordinate.
Source: `05-elimination.tex:103–135,627–635,710–729,737–759`. -/
theorem first_at_center (uncut : H.endpoint.NoCut) (current : ScheduledCurrentRetest V.lower)
    (laws : ScheduledPreparedRouteLaws source) (graph : H.endpoint.GraphRecipe)
    {w : Fin (V.lower.d+1)} (transverse : ScheduledTransverse V.lower w)
    (visible : Visible V.width (scheduledSamples V.lower w)) :
    ∃ (Y : ScheduledPromotionReplay V.lower (packetOrdinaryFlag V.lower.field.core V.lower.anchors)
        (scheduledSamples V.lower w))
      (U : Y.Calibrated) (G : U.Solution w),
      ScheduledRebasedStart Y.extension G.result ∧ G.result.NoCut ∧ G.result.n ≤ V.lower.n ∧
      ∃ (t : ℕ → ℕ) (ht : StrictMono t) (Q : V.Past (G.result.selectAnchors t ht)) (q : ℕ),
        Q.clock = G.selected ∘ t ∧
        Q.ConditionedAt q (fun a => |scheduledSamples V.lower w (G.selected (t a))|) 2 := by
  obtain ⟨q, ⟨Z⟩⟩ := ScheduledActiveRows.exists_rows V.lower
  obtain ⟨R, tick, ready⟩ := initial_ready Z uncut
  obtain ⟨paid, cost⟩ := ready (fun a => |scheduledSamples V.lower w a|)
    (visible.nonzero.mono fun _ h => abs_pos.mpr h)
  obtain ⟨z, last⟩ : ∃ z : Fin V.lower.n, z.val+1 = V.lower.n := by
    obtain ⟨_, _, z, last, _⟩ := transverse
    exact ⟨z, last⟩
  obtain ⟨Y, U, G, prior, ok, size, _, t, ht, Q, eq, bounds⟩ := R.visible_first
    (initialRows Z) z (Z.slice z) Z.frozen current laws (V.lower_graph graph)
    (V.lower_uncut uncut) transverse visible last cost paid
  rw [tick, Function.id_comp] at eq
  exact ⟨Y, U, G, prior, ok, size, t, ht, Q, q, eq, bounds⟩

#print axioms initial_ready
#print axioms first_at_center

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
