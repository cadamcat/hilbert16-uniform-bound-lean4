import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBelow
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleResponse
/-! # Reading the rank of the actual visible scalar -/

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
theorem nonzero (sees : Visible V.width (scheduledSamples V.lower V.slot)) :
    ¬ (E.slots j).core.tree.array.IsZero :=
  scheduled_nonzero_data E j (h.visible sees).nonzero

include h in
theorem leading_case (formation : ScheduledPreparedFormationOn source)
    (sees : Visible V.width (scheduledSamples V.lower V.slot)) :
    Solved V ∨ ∃ (G : ScheduledLeading E j) (r : ℕ), G.Order r := by
  obtain ⟨G⟩ := ScheduledLeading.of_active formation (h.nonzero sees)
  rcases G.alternatives with nz | ⟨r, order⟩
  · exact Or.inl (h.solved_unit formation G nz)
  · exact Or.inr ⟨G, r, order⟩

include h in
theorem reduced_case (formation : ScheduledPreparedFormationOn source)
    (sees : Visible V.width (scheduledSamples V.lower V.slot)) {rank : ℕ} (low : ScheduledBelow E j rank) :
    Solved V ∨ ∃ G : ScheduledLeading E j, ∃ r < rank, G.Order r := by
  obtain ⟨G, nz | lower⟩ := low.resolve_left (h.nonzero sees)
  · exact Or.inl (h.solved_unit formation G nz)
  · exact Or.inr ⟨G, lower⟩

end Request

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
