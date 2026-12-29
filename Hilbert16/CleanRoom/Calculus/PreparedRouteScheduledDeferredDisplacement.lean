import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredMotion
/-! # Physical references above a negligible transverse displacement -/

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


namespace Terminal

variable (T₀ : Terminal V)

theorem physical_error (high : 1 < p) (tiny : FloorNegligible V.width V.line.transverse) :
    FloorNegligible (alongFloor V.width T₀.clock T₀.strict)
      (fun a => T₀.physical a - T₀.mark.position.input (T₀.last.anchors.point a)) := by
  obtain ⟨K, pos, on⟩ := V.line.step_bound high
  refine scheduled_negligible_add (y := T₀.center) ?_ T₀.error
  have small : FloorNegligible (alongFloor V.width T₀.clock T₀.strict) (V.line.transverse ∘ T₀.clock) :=
    fun M => T₀.strict.tendsto_atTop.eventually (tiny M)
  refine scheduled_negligible_bound pos.le ?_ small
  filter_upwards [T₀.strict.tendsto_atTop.eventually on] with a h
  rw [← dist_eq_norm, Real.norm_eq_abs]
  exact (T₀.mark.paired.line_dist _ _ _).trans_le h

end Terminal

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
