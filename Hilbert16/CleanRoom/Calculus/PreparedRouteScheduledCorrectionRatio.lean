import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayComparisonInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthRatio
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Monomial ratios after a selected correction -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest

theorem scheduled_correction_ratio (Z : D.Correction)
    (y : ℕ → Space (D.n+D.k)) (pt : ∀ a, y a = D.anchors.point (Z.index a) + Z.offset a)
    (formation : ScheduledPreparedFormationOn source) (uncut : D.NoCut)
    {z : ℕ → Space (D.n+D.k)} (near : D.NearSamples Z.index z)
    {β : Space D.m} (strict : 0 < exponentOfCoordinates D.m β)
    {M : ℝ} (pos : 0 < M)
    (size : ∀ᶠ a in atTop, dist (y a) (z a) ≤ M * monomialValue D.field β (z a)) :
    Tendsto (fun a => monomialValue D.field β (y a) / monomialValue D.field β (z a))
      atTop (𝓝 1) := by
  have fixed : ∀ᶠ a in atTop, ∀ j, y a (Fin.natAdd D.n (D.oldFree j)) =
      z a (Fin.natAdd D.n (D.oldFree j)) := by
    filter_upwards [near 1 one_pos] with a ha j
    rw [pt, Pi.add_apply, Z.fixed, add_zero]
    exact (ha.2 j).symm
  have same : D.field.monomial (exponentOfCoordinates D.m β) = monomialValue D.field β := by
    funext x
    simp only [RealPacketField.monomial, exponentCoordinates_ofCoordinates, monomialValue]
  rw [← same] at size ⊢
  exact (near.width_ratio (y := y) Z.strict uncut formation strict pos size fixed).2

#print axioms scheduled_correction_ratio

end Hilbert16.CleanRoom.Route
