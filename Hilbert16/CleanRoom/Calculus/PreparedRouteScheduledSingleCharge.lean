import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChargeScale
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleCompose
/-! # The old denominators at a first-order substitution -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledRatioGraph

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest ContinuousLinearMap

variable {w : Fin (D.d+1)} {ν : FlagExponent D.m} {r : Space D.n → ℝ}
  (G : ScheduledRatioGraph D w ν r)
  (p : ScheduledPreparedRetention E D) (z : Fin E.n)

variable {s : ℕ → ℕ} {t : ℕ → ℕ} {ht : StrictMono t}

private theorem raised_same {a b : ℕ} (e : Fin a ↪o Fin b) (same : b = a)
    (keep : ∀ i, (e i).val = i.val) (β : Space a) : HEq β (extendScaleCoefficient e β) := by
  subst b
  apply heq_of_eq
  funext j
  have eq := extendScaleCoefficient_old e β j
  rw [show e j = j from Fin.ext (keep j)] at eq
  exact eq.symm

def raised (β : Space E.m) : Space G.result.m :=
  extendScaleCoefficient G.chart.oldNode (extendScaleCoefficient p.node β)

theorem raised_samples (samples : p.ExactSamples s) (β : Space E.m) (a : ℕ) :
    monomialValue G.result.field (G.raised p β) (G.result.anchors.point a) =
      monomialValue E.field β (E.anchors.point (s (G.chart.subsequence a))) := by
  rw [raised, scheduled_monomial_map (D := D) (E := G.result) G.chart.toRealPacketMap _
    _ (G.result.anchors.admissible a)]
  have hit : G.chart.map (G.result.anchors.point a) = D.anchors.point (G.chart.subsequence a) := by
    rw [G.anchors, G.chart.exact_hit]
  rw [hit]
  simp only [monomialValue, extendScaleCoefficient_sum]
  exact congrArg (fun r : ℝ => Real.exp (-r)) (Finset.sum_congr rfl fun j _ =>
    congrArg (β j * ·) (samples.scale _ j))

end Hilbert16.CleanRoom.Route.ScheduledRatioGraph
