import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectionRatio
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayComparisonInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDiscrepancy
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayEndpoint
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayTangent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayWidthAgreement
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # The current width on the corrected physical chart -/

set_option autoImplicit false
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

variable {R} (C : R.Coordinates q d) (Z : R.result.Correction)

def correctedWidth (a : ℕ) :=
  monomialValue R.result.field R.pair.width (Z.result.anchors.point a)

/-- The displacement is small in the trial width on the slice
of fixed original free coordinates. Hence the current width at
the exact hit has ratio one to its trial value.
Source: `05-elimination.tex:383–400,750–767`. -/
theorem corrected_ratio (formation : ScheduledPreparedFormationOn source)
    {N t : ℕ} {M : ℝ} (pos : 0 < M)
    (points : ∀ a, C.Corrected N t M (Z.index a) (Z.result.anchors.point a)) :
    Tendsto (fun a => correctedWidth (R := R) Z a / R.trialWidth (Z.index a)) atTop (𝓝 1) := by
  have near : R.result.NearSamples Z.index (R.pair.comparisonPoint ∘ Z.index) :=
    fun r hr => Z.strict.tendsto_atTop.eventually (R.pair.comparison_near r hr)
  refine scheduled_correction_ratio Z Z.result.anchors.point Z.point formation R.pair.uncut near R.pair.positive pos ?_
  filter_upwards [Z.strict.tendsto_atTop.eventually (R.trial_small.eventually (ge_mem_nhds one_pos))] with a on
  exact (points a).displacement.trans (mul_le_mul_of_nonneg_left
    (pow_le_of_le_one (show 0 ≤ R.trialWidth (Z.index a) from (Real.exp_pos _).le) on (by omega)) pos.le)

end Coordinates

#print axioms Coordinates.corrected_ratio

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
