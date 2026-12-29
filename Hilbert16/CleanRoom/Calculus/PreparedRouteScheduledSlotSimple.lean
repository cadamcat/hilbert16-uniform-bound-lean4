import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotEntry
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleResponse
/-! # The first-order visible step for a selected leading term -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route


open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T Tag : Type} {m₀ n₀ k₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {b : Space (n + 1)} {P : RealPacketField T F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) b} {B : PacketRegimeWitness (Y 0).core}


open Hilbert16.Retest Hilbert16.EliminationCharts

variable {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d+1)} {G : ScheduledLeading H.endpoint i} {p : ℕ}

namespace ScheduledDirection

variable (U : ScheduledDirection G p)


open scoped Topology

variable {Tag' : Type} {m' k' n' d' : ℕ} {F' : FlagSignature m' k'} {free' : Fin k₀ ↪o Fin k'}
    {b' : Space n'} {u' : Space 1}
    {Y' : Fin (d'+1) → RealPacketField Tag' F' (n'+1) (Fin.append b' u')}
    {B' : PacketRegimeWitness (Y' 0).core} {H' : ScheduledPreparedChain source free' Y' B'}
    {i' : Fin (d'+1)} {p' l' : ℕ} {C' : ScheduledEvenCenter H' i' p' l'} {V' : C'.VisibleCall}


open ScheduledEvenCenter.VisibleCall.Past

variable {P₀ : V'.Past H.endpoint}

include U in
set_option maxHeartbeats 1000000 in
theorem simple_visible (laws : ScheduledPreparedRouteLaws source) (all : ScheduledRebaseFamilies source)
    (task : P₀.Request i (values V')) (order : G.Order p) (simple : p = 1)
    (sees : Visible V'.width (scheduledSamples V'.lower V'.slot)) : Solved V' := by
  have costs := G.costs laws.formation task.uncut order
  have lead : ∀ᶠ j in atTop, (values V' ∘ P₀.clock) j ^ 1 ≤ G.factor j := by
    filter_upwards [task.samples, costs] with a h cap
    rw [pow_one]
    exact (congrArg (fun r : ℝ => |r|) h.symm).trans_le cap.1
  obtain ⟨q, S, N, ready⟩ := task.ready
  obtain ⟨Q, clock, read, bound⟩ := U.enter_ready S task.uncut ready lead
  have old : Q.Ready S (values V' ∘ Q.clock) N := by rw [clock]; exact bound
  obtain ⟨transverse, visible⟩ := U.first_visible laws.formation task.uncut simple order (task.visible sees)
  have good := U.uncut task.uncut
  have graph := U.graph task.graph
  refine Q.first_response laws all graph good (task.family _ U.initial graph good)
    task.degree task.size S old transverse visible ?_ G.nonnegative
    (U.scalar_entry task.uncut task.represents Q read)
  filter_upwards [U.strict.tendsto_atTop.eventually task.samples, U.strict.tendsto_atTop.eventually costs]
    with a h cap
  rw [clock, Function.comp_apply]
  exact ((congrArg (fun r : ℝ => |r|) h.symm).trans_le cap.2).trans_eq
    (congrArg (fun r : ℝ => |r|) (U.normalized_samples a).symm)

end ScheduledDirection

end Hilbert16.CleanRoom.Route
