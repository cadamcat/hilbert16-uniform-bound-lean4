import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayCalibrated
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDiscrepancy
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFreshRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPullReference
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayWidthAgreement
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # Reference scales and clocks of the independent comparison -/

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

open Hilbert16.Retest Hilbert16.FlagSequences Hilbert16.EliminationCharts

variable {q : ScheduledPreparedPosition source (E.n+E.k)}
  {i : Fin (q.before.d+1)} {change : q.before.Correction}
  {g : ScheduledPreparedRetention change.result D} {comp : Fin (q.before.d+1) → Prop}
  {t s : ℕ → ℕ} (same : g.SameStage t comp) (pass : g.Passive)
  (uncut : q.before.NoCut) (refined : D.NoCut)
  {ν : FlagExponent D.m} {r : Space D.n → ℝ}
  (A₀ : ScheduledCalibratedInput D (g.slot i) ν r)

theorem sample_monomial (a : ℕ) :
    A₀.result.field.monomial A₀.width (A₀.result.anchors.point a) =
      D.field.monomial ν (D.anchors.point (A₀.openInput.clock a)) := by
  simp only [width, RealPacketField.monomial, raiseExponent,
    exponentCoordinates_ofCoordinates, extendScaleCoefficient_sum]
  exact congrArg (fun z : ℝ => Real.exp (-z)) (Finset.sum_congr rfl fun j _ =>
    congrArg (exponentCoordinates D.m ν j * ·) (A₀.scales a j))

variable {order target : ℕ}
    (L : ScheduledComparedLift E A₀.result q
      (original (C := change) (w := i) same pass uncut refined A₀)
      A₀.width A₀.ratio (s ∘ t ∘ A₀.openInput.clock) order target)

theorem index_at (exactSamples : g.ExactSamples t)
    (tick : change.result.chain.index = E.chain.index ∘ s) :
    L.result.chain.index = E.chain.index ∘ L.pair.clock := by
  rw [L.indices, L.index, A₀.index]
  funext a
  exact (exactSamples.clock _).trans (congrFun tick _)

/-- The reference width has the same asymptotic ratio to the
center width along the selected indices as at the initial calibration.
Source: `05-elimination.tex:387–400,750–767`. -/
theorem reference_limit {ρ : ℕ → ℝ}
    (limit : Tendsto (fun a => D.field.monomial ν (D.anchors.point a) / ρ (s (t a))) atTop (𝓝 1)) :
    Tendsto (fun a => L.referenceWidth a / ρ (L.pair.clock a)) atTop (𝓝 1) := by
  refine (limit.comp (A₀.openInput.strict.comp L.strict).tendsto_atTop).congr fun a => ?_
  rw [L.indices]
  exact congrArg (· / ρ (s (t (A₀.openInput.clock (L.clock a))))) (A₀.sample_monomial (L.clock a)).symm

#print axioms sample_monomial
#print axioms index_at
#print axioms reference_limit

end Hilbert16.CleanRoom.Route.ScheduledCalibratedInput
