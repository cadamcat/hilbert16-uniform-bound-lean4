import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredPromotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledVisibleDirection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotFlatUnit
/-! # The visible step using both smaller-dimensional assertions -/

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

set_option maxHeartbeats 900000 in
/-- The nonzero transverse case is discharged at once by the
lower deferred family. No new call of the same rank is required.
Source: `05-elimination.tex:741–768,790–868`. -/
theorem visible_from_lower
    (laws : ScheduledPreparedRouteLaws source) (all : ScheduledRebaseFamilies source)
    (task : P₀.Request i (values V')) (order : G.Order p)
    (sees : Visible V'.width (scheduledSamples V'.lower V'.slot))
    (lower : ∀ (C : U.Center (alongFloor V'.width P₀.clock P₀.strict)),
      C.call.lower.GraphRecipe → C.call.lower.NoCut → ScheduledRetestFamily C.call.lower →
      Visible C.call.width (scheduledSamples C.call.lower C.call.slot) →
      Tendsto (scheduledSamples C.call.lower C.call.slot) atTop (𝓝 0) → Solved C.call)
    (deferred : ∀ (C : U.Center (alongFloor V'.width P₀.clock P₀.strict)),
      C.call.lower.GraphRecipe → C.call.lower.NoCut → ScheduledRetestFamily C.call.lower →
      FloorNegligible C.call.width (scheduledSamples C.call.lower C.call.slot) →
      Tendsto (scheduledSamples C.call.lower C.call.slot) atTop (𝓝 0) →
      ∃ T₀ : Terminal C.call, T₀.Deferred)
    (smaller : ∀ (D : ScheduledPreparedEndpoint source) (Q : V'.Past D) (h : Fin (D.d+1)),
      D.n ≤ n+1 → Q.Request h (values V') →
      ∀ (L : ScheduledLeading D h) (r : ℕ), r < p → L.Order r → Solved V') : Solved V' := by
  refine U.visible_step_of_negligible laws all task order sees lower ?_ smaller
  intro C floor _ small
  obtain ⟨_, graph, ok, family, _, tends⟩ := C.lower_data task.graph task.uncut task.family
  obtain ⟨T₀, response⟩ := deferred C graph ok family small tends
  obtain ⟨_, _, J, unit⟩ := response.promoted laws all (U.uncut task.uncut) floor small C.high
    (fun _ pos le => Nat.dvd_factorial pos le) (Nat.factorial_pos p) U.analytic U.coefficient U.top
  exact Center.visible_unit J laws.formation all task order sees unit

end ScheduledDirection

end Hilbert16.CleanRoom.Route
