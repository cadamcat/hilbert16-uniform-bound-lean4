import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCalibrationCharge
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChargePosition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCharged
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlain
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The earlier marked equation on the calibrated product -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledCalibratedInput

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest

open private extended from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCalibrationCharge

variable {w : Fin (D.d+1)} {ν : FlagExponent D.m} {r : Space D.n → ℝ}
  (A₀ : ScheduledCalibratedInput D w ν r)

/-- Every designated position from before introducing the
independent transverse variable has a matched position. Its
input is read at the independent arguments and the bound for
the remaining denominators starts at that same occurrence.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–269,436–461`. -/
theorem earlier (uncut : D.NoCut)
    {q : ScheduledPreparedPosition source (D.n+D.k)} (member : q ∈ D.path) :
    ∃ z ∈ A₀.result.path, ∃ (g : ScheduledPreparedRetention q.before z.before) (clock : ℕ → ℕ),
      g.SameStage clock g.LeadingComparison ∧ g.Passive ∧ g.step q.instruction z.instruction ∧ g.EarlierPairs clock ∧
      (∀ᶠ x in A₀.result.sourceFilter, g.project (z.input x) = q.input (A₀.openInput.input x)) ∧
      (ChargedSince D (q.before.path.length+1) (exponentCoordinates D.m ν) →
        ChargedSince A₀.result (z.before.path.length+1)
          (exponentCoordinates A₀.result.m (raiseExponent A₀.openInput.node ν))) := by
  obtain ⟨E, p, t, f, s, hs, retest, _, plain, map, moves, _, _, count, keep, _⟩ := A₀.history
  obtain ⟨z, hz, g, clock, same, ins, action, deep, germ, cost⟩ := matched_position retest uncut member
  refine ⟨_, plain.prior z hz, g, clock, same, ins.2.2.1, action, deep, ?_, ?_⟩
  · filter_upwards [moves.eventually germ] with y hold
    rw [map]
    exact hold.self_of_nhds
  · intro paid
    rw [raiseExponent, exponentCoordinates_ofCoordinates]
    exact ((cost _ paid).plain plain).change (extended p.node A₀.openInput.node count keep _)

#print axioms earlier

end Hilbert16.CleanRoom.Route.ScheduledCalibratedInput
