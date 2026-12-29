import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterDirection
/-! # The pending parameter on the earlier independent product -/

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


namespace Independent

variable {R} {ρ : ℕ → ℝ} (U : R.Independent ρ) {η : Fin (R.position.before.n+R.position.before.k)}

theorem parameter_entry (idx : U.parameter = U.paired.position η) :
    (fun i => U.prepared.direction U.parameter (row U.argument i)) = Pi.single η 1 := by
  rw [idx]
  exact funext (ScheduledCalibratedInput.retained_direction (q := R.position)
    (change := U.change) (i := R.paired.slot V.widthSlot) U.same U.pass U.old U.refined U.prepared η)

theorem parameter_axis (idx : U.parameter = U.paired.position η) (new : η ∉ range R.paired.position) :
    U.prepared.direction U.parameter (Fin.castAdd U.prepared.result.k U.argument.axis) = 0 := by
  apply U.prepared.axis_zero
  have shift := R.passive.1 (Fin.last n)
  have old : n+1 ≤ R.position.before.n := by
    change C.center.ambient.endpoint.n ≤ R.position.before.n
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding R.paired.ordinary
  have size : R.position.before.n ≤ U.input.n := by
    change U.change.result.n ≤ U.input.n
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding U.paired.ordinary
  let j := R.paired.ordinary (Fin.last n)
  have later : (U.paired.ordinary j).val = U.input.n - R.position.before.n + j.val :=
    U.pass.1 j
  have same : j.val = R.position.before.n - (n+1) + n := shift
  intro i hi eq
  have keep : U.paired.ordinary j = i := Fin.ext (by omega)
  apply new
  refine ⟨Fin.castAdd k (Fin.last n), U.paired.position_injective ?_⟩
  have first : R.paired.position (Fin.castAdd k (Fin.last n)) =
      Fin.castAdd R.position.before.k j := by
    erw [ScheduledPreparedRetention.position, Fin.addCases_left]
  rw [first]
  erw [ScheduledPreparedRetention.position, Fin.addCases_left]
  exact (congrArg (Fin.castAdd U.input.k) keep).trans (eq.trans idx)

end Independent

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
