import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotSmaller
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterStep
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotInverse
/-! # The complete inverse at the next directional call -/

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

variable {U} {δ : NumericalWidth} {C : U.Center δ} {E : ScheduledPreparedEndpoint source}
    {R : C.call.Past E} (J : R.Lift)

def physical := U.input ∘ J.actual.physicalMap

theorem step (formation : ScheduledPreparedFormationOn source)
    (uncut : H.endpoint.NoCut) :
    ScheduledPhysicalStep J.result H.endpoint (physical J) (selected J) J.actual.value (4*J.power+1) := by
  have lifted := J.physical_step formation (U.uncut uncut)
  have both := lifted.comp U.affine_step (J := 0) (Eventually.of_forall fun a => (pow_zero _).le)
  exact both

theorem visible_step (formation : ScheduledPreparedFormationOn source)
    (uncut : H.endpoint.NoCut) (order : G.Order p)
    {δ₀ : NumericalWidth} (sees : Visible δ₀ (scheduledSamples H.endpoint i)) :
    ScheduledPhysicalStep J.result H.endpoint (physical J) (selected J)
      (fun a => |scheduledSamples H.endpoint i (selected J a)|) (4*J.power+1) := by
  have pos := (strict J).tendsto_atTop.eventually (sees.nonzero.mono fun _ h => abs_pos.mpr h)
  simpa only [one_mul] using (step J formation uncut).rescale
    (σ := fun a => |scheduledSamples H.endpoint i (selected J a)|) pos
    (J := 1) ((value_bound J formation uncut order).mono fun _ h => (pow_one _).trans_le h)

theorem floor_step (formation : ScheduledPreparedFormationOn source)
    (uncut : H.endpoint.NoCut) :
    ∃ M, ScheduledPhysicalStep J.result H.endpoint (physical J) (selected J) (δ.value ∘ selected J) M := by
  obtain ⟨K, _, le⟩ := visible_width J formation
  refine ⟨K * (4*J.power+1), (step J formation uncut).rescale
    (Eventually.of_forall fun _ => δ.positive _) ?_⟩
  filter_upwards [le] with a h
  exact h.trans_eq (abs_of_pos (Real.exp_pos _))

end Center

end ScheduledDirection

end Hilbert16.CleanRoom.Route
