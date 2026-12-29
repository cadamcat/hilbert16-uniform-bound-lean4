import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessOpening
/-! # The width and the surviving ordinary parameter on the thickness graph -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledThicknessOpening

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.OneRateLayers
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source} {w : Fin (D.d + 1)} {ν : FlagExponent D.m} {c : ℝ}
  (U : ScheduledThicknessOpening D w ν c)

def exponent := raiseExponent U.solved.chart.oldNode (raiseExponent U.retest.paired.node ν)

theorem width (x : Space (U.solved.result.n + U.solved.result.k))
    (hx : x ∈ U.solved.result.field.core.realDomain) :
    U.solved.result.field.monomial U.exponent x =
      U.retest.result.field.monomial (raiseExponent U.retest.paired.node ν) (U.solved.chart.map x) := by
  let η := raiseExponent U.retest.paired.node ν
  change U.solved.result.field.monomial (raiseExponent U.solved.chart.oldNode η) x =
    U.retest.result.field.monomial η (U.solved.chart.map x)
  simp only [RealPacketField.monomial, raiseExponent,
    exponentCoordinates_ofCoordinates, extendScaleCoefficient_sum]
  exact congrArg (fun t : ℝ => Real.exp (-t)) (Finset.sum_congr rfl fun j _ =>
    congrArg (exponentCoordinates U.retest.result.m η j * ·) (U.solved.chart.current_scale x hx j))

theorem sample_width (a : ℕ) :
    U.solved.result.field.monomial U.exponent (U.solved.result.anchors.point a) =
      D.field.monomial ν (D.anchors.point (U.selected a)) := by
  refine (U.width _ (U.solved.result.anchors.admissible a)).trans ?_
  rw [U.solved.anchors, U.solved.chart.exact_hit, (U.samples.read _).monomial, U.samples.hit]
  rfl

end Hilbert16.CleanRoom.Route.ScheduledThicknessOpening
