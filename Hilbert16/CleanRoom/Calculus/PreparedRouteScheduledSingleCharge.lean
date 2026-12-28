import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChargeScale
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCharged
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleCompose
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorUnitStore
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The old denominators at a first-order substitution -/

set_option autoImplicit false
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

/-- The selected graph and final tail preserve the previous
charges at any new width whose fixed power is below the old one.
Source: `05-elimination.tex:264–281,436–461,710–729,799–816`. -/
theorem rescale_charges (samples : p.ExactSamples s)
    (uncut : (G.result.selectAnchors t ht).NoCut)
    {start : ℕ} {β : Space E.m} {δ : Space G.result.m} {N : ℕ}
    (paid : ChargedSince (G.result.selectAnchors t ht) start (extendScaleCoefficient p.node β))
    (le : ∀ᶠ a in atTop, monomialValue G.result.field δ (G.result.anchors.point a) ^ N ≤
      monomialValue E.field β (E.anchors.point (s (G.chart.subsequence a)))) :
    ChargedSince (G.result.selectAnchors t ht) start δ := by
  have eq : HEq (extendScaleCoefficient p.node β) (G.raised p β) :=
    raised_same G.chart.oldNode G.scale G.node _
  refine ChargedSince.rescale (E := G.result.selectAnchors t ht) (start := start)
    (β := G.raised p β) (δ := δ) (power := N) (paid.change eq) uncut ?_
  filter_upwards [ht.tendsto_atTop.eventually le] with a bound
  exact bound.trans_eq (G.raised_samples p samples β (t a)).symm

#print axioms raised_samples
#print axioms rescale_charges

end Hilbert16.CleanRoom.Route.ScheduledRatioGraph
