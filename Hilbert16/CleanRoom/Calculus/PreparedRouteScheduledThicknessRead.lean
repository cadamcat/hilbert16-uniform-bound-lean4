import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessOpening
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The width and the surviving ordinary parameter on the thickness graph -/

set_option autoImplicit false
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

theorem exponent_pos (pos : 0 < ν) : 0 < U.exponent := by
  have h := raiseExponent_strictMono U.retest.paired.node pos
  change raiseExponentAdd U.retest.paired.node 0 < _ at h
  rw [map_zero] at h
  have hh := raiseExponent_strictMono U.solved.chart.oldNode h
  change raiseExponentAdd U.solved.chart.oldNode 0 < U.exponent at hh
  rwa [map_zero] at hh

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

/-- The extra ordinary argument survives the transverse solve as
the first independent coordinate. The strict factor uses the
current scales of the solved product.
Source: `05-elimination.tex:233–245,345–352,750–767`. -/
theorem parameter (transverse : ScheduledTransverse D w) :
    ∃ j : Fin U.solved.result.n, j.val = 0 ∧
      ∀ x ∈ U.solved.result.field.core.realDomain,
        (U.solved.result.slots (U.solved.slot (U.retest.paired.slot w))).value x =
          (c + packetOrdinaryInput x j) * U.solved.result.field.monomial U.exponent x := by
  have nz : 0 < D.n := by
    obtain ⟨_, _, z, _, _, _, _⟩ := transverse
    exact Nat.zero_lt_of_lt z.isLt
  let j : Fin U.solved.result.n := ⟨0, U.dimension.symm ▸ nz⟩
  refine ⟨j, rfl, fun x hx => ?_⟩
  refine (U.solved.reads _ _ hx).trans ((U.solved.equation _ hx).trans ?_)
  exact congrArg₂ (· * ·) (congrArg (c + ·) (U.solved.ordinary x j U.axis U.first.symm))
    (U.width x hx).symm

#print axioms exponent_pos
#print axioms width
#print axioms sample_width
#print axioms parameter

end Hilbert16.CleanRoom.Route.ScheduledThicknessOpening
