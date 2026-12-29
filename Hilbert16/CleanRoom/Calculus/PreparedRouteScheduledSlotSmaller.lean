import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterVisibleCosts
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotCenter
/-! # The smaller-order numerical continuation on the actual chart -/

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

namespace Center

open ScheduledEvenCenter.VisibleCall.Past

variable {U} {δ : NumericalWidth} {C : U.Center δ}
  {E : ScheduledPreparedEndpoint source} {R : C.call.Past E} (out : R.Output)

include out in
theorem lift (laws : ScheduledPreparedRouteLaws source) (all : ScheduledRebaseFamilies source)
    (uncut : H.endpoint.NoCut) (total : E.n + E.k = n+k) (sees : Visible C.call.width (scheduledSamples C.call.lower C.call.slot)) :
    Nonempty R.Lift :=
  out.lift_visible laws all (U.uncut uncut) C.high (fun _ pos le => Nat.dvd_factorial pos le)
    (Nat.factorial_pos p) U.analytic U.coefficient U.top total sees (C.choice.imp And.left And.right)

variable (J : R.Lift)

def selected := U.clock ∘ J.actual.atInput

theorem strict : StrictMono (selected J) := U.strict.comp J.actual.atInput_strict

theorem index : J.result.chain.index = H.index ∘ selected J := J.index

theorem visible_width (formation : ScheduledPreparedFormationOn source) :
    Visible (alongFloor δ (selected J) (strict J)) J.actual.value :=
  J.actual_visible formation (visible_parent C.choice)

theorem value_bound (formation : ScheduledPreparedFormationOn source) (uncut : H.endpoint.NoCut)
    (order : G.Order p) :
    ∀ᶠ a in atTop, |scheduledSamples H.endpoint i (selected J a)| ≤ J.actual.value a := by
  filter_upwards [(strict J).tendsto_atTop.eventually (G.costs formation uncut order),
    J.bounded_input formation C.high] with a first second
  exact first.2.trans ((congrArg (fun r : ℝ => |r|) (U.normalized_samples _).symm).trans_le second)

end Center

end ScheduledDirection

end Hilbert16.CleanRoom.Route
