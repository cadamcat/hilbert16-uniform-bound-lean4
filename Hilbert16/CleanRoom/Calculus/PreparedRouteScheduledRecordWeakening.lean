import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredDemand
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredResponse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPhysicalInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAllColumns
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
/-! # Weakening the accuracy of the returned column and record -/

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


variable {a b₁ q : ℕ} {S : Rows V q} {ξ : Fin (E.n+E.k)}
  {σ : ℕ → ℝ} {v : Space (R.position.before.n+R.position.before.k)}

theorem Response.weaken (resp : R.Response S ξ v σ b₁) (positive : ∀ j, 0 < σ j)
    (small : Tendsto σ atTop (𝓝 0)) (le : a ≤ b₁) : R.Response S ξ v σ a := by
  obtain ⟨K, hK, on⟩ := resp
  refine ⟨K, hK, ?_⟩
  filter_upwards [on, small.eventually (ge_mem_nhds one_pos)] with j h low
  obtain ⟨d, held, unit, hit, cap⟩ := h
  exact ⟨d, held, unit, hit, fun i hi => (cap i hi).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (positive _).le low le) hK.le)⟩

namespace Terminal.Records

variable {T₀ : Terminal V} {D : T₀.Supply} {I : T₀.Occurrence D}
    {R} {J : Records I R}

theorem Accurate.weaken (on : J.Accurate b₁) (le : a ≤ b₁) : J.Accurate a := by
  obtain ⟨K, hK, acc⟩ := on
  refine ⟨K, hK, ?_⟩
  filter_upwards [acc, J.small.eventually (ge_mem_nhds one_pos)] with j h low
  have cap := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (J.positive _).le low le) hK
  exact ⟨h.1.trans cap, h.2.trans cap⟩

end Terminal.Records
#print axioms Response.weaken
#print axioms Terminal.Records.Accurate.weaken

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
