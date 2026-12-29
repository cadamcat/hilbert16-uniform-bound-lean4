import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayInvert
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayEndpoint
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixBoxes
/-! # Image domains at the original trial centers -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledComparedLift

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.Retest Hilbert16.FlagSequences Hilbert16.EliminationCharts

variable {p : ScheduledPreparedPosition source (E.n+E.k)}
  {w : Fin (p.before.d+1)} {extra order target : ℕ} {X : ScheduledTransverseInput p.before D w extra}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {s : ℕ → ℕ}
  (R : ScheduledComparedLift E D p X ν r s order target)

open ContinuousLinearMap

variable {q d : ℕ}

namespace Coordinates

open ScheduledPreparedEndpoint

variable {R} (C : R.Coordinates q d) (Z : R.result.Correction)

private theorem correction_near {D : ScheduledPreparedEndpoint source} (Z : D.Correction) :
    D.NearSamples Z.index Z.result.anchors.point := by
  intro r hr
  filter_upwards [Z.small.eventually (ball_mem_nhds _ hr)] with a ha
  rw [Z.point]
  exact ⟨mem_ball.mpr (by rw [dist_eq_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.mp ha),
    fun i => add_eq_left.mpr (Z.fixed a i)⟩

end Coordinates

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
