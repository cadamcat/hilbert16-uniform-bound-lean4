import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChargeRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCharged
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlain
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
/-! # Retention of the old width charges on the independent chart -/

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

private theorem extended {l m n : ℕ} (a : Fin l ↪o Fin m) (b : Fin l ↪o Fin n)
    (count : m = n) (keep : ∀ i, (b i).val = (a i).val) (γ : Space l) :
    HEq (extendScaleCoefficient a γ) (extendScaleCoefficient b γ) := by
  subst n
  have eq : b = a := by
    apply RelEmbedding.ext
    exact fun i => Fin.ext (keep i)
  subst b
  rfl

variable {w : Fin (D.d+1)} {ν : FlagExponent D.m} {r : Space D.n → ℝ}
  (A₀ : ScheduledCalibratedInput D w ν r)

/-- At the independent transverse argument, earlier negative powers
are retested at the same matched positions. The coordinate equation
and the rotation back to the last variable add none.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–269,436–461`. -/
theorem charges (uncut : D.NoCut) {start : ℕ}
    (paid : ChargedSince D start (exponentCoordinates D.m ν)) :
    ∃ skip, skip ≤ 1 ∧ ChargedSince A₀.result (start+skip)
      (exponentCoordinates A₀.result.m (raiseExponent A₀.openInput.node ν)) := by
  obtain ⟨E, p, t, f, s, hs, retest, _, plain, _, _, _, _, count, keep, _⟩ := A₀.history
  obtain ⟨skip, le, good⟩ := paid.retest uncut retest
  rw [raiseExponent, exponentCoordinates_ofCoordinates]
  exact ⟨skip, le, (good.plain plain).change (extended p.node A₀.openInput.node count keep _)⟩

#print axioms charges

end Hilbert16.CleanRoom.Route.ScheduledCalibratedInput
