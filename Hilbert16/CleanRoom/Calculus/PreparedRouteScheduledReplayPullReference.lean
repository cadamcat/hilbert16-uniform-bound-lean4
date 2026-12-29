import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayCalibrated
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDiscrepancy
/-! # The selected reference input on a calibrated replay -/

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

/-- Pull the calibrated sample back through the independent
coordinate and the selected retest. Both selections are the ones
used in the chronological comparison.
Source: `05-elimination.tex:233–245,387–400`. -/
theorem pull_reference {order target : ℕ} (exactSamples : g.ExactSamples t)
    {z : ℕ → Space (q.before.n+q.before.k)}
    (points : ∀ a, change.result.anchors.point a = z (s a))
    (L : ScheduledComparedLift E A₀.result q
      (original (C := change) (w := i) same pass uncut refined A₀)
      (raiseExponent A₀.openInput.node ν) (fun x => r (x ∘ A₀.openInput.indexEquiv))
      (s ∘ t ∘ A₀.openInput.clock) order target)
    (a : ℕ) :
    (original (C := change) (w := i) same pass uncut refined A₀).input (L.reference a) =
      z (L.pair.clock a) := by
  rw [L.indices]
  exact (congrArg g.project (A₀.points (L.clock a))).trans
    ((exactSamples.hit _).trans (points _))

end Hilbert16.CleanRoom.Route.ScheduledCalibratedInput
