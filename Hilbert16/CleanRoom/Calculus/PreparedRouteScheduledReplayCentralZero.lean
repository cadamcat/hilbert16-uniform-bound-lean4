import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonTransfer
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierUncut
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledMonomialTest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayCentralWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySeparation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleEquation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthGap
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # A strict monomial on both sides of the transverse displacement -/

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




theorem central_difference (formation : ScheduledPreparedFormationOn source)
    (member : p ∈ E.path) (solved : singleEquation p.instruction w)
    (regular : ScheduledTransverse p.before w) (tick : X.clock = p.index ∘ s)
    (form : ScheduledRatio r) (depth : 1 ≤ target)
    {μ : FlagExponent p.before.m} (pos : 0 < μ) :
    Tendsto (fun x => (p.before.field.monomial μ (R.central x) - p.before.field.monomial μ (R.physical x)) /
      monomialValue R.result.field R.pair.width x) R.result.sourceFilter (𝓝 0) := by
  obtain ⟨K, hK, gap⟩ := R.separation member solved regular tick form depth
  have uncut := E.chain.earlier_uncut R.pair.center p member
  have same : X.clock ∘ R.clock = p.index ∘ R.pair.clock := by rw [tick, R.indices]; rfl
  refine Metric.tendsto_nhds.mpr fun ε hε => ScheduledPreparedEndpoint.source_of_sequences ?_
  intro t z ht near
  have actual := R.physical_source.map_near near ht
  rw [same] at actual
  have center := (R.central_source member).map_near near ht
  have change := actual.width_difference (p.strict.comp (R.pair.strict.comp ht)) center uncut formation pos
    (w := fun a => monomialValue R.result.field R.pair.width (z a)) (fun _ => Real.exp_pos _) hK
    (((near.tendsto_source ht).eventually gap).mono fun _ h => (dist_comm _ _).trans_le h)
  exact Metric.tendsto_nhds.mp change ε hε

def transported (μ : FlagExponent p.before.m) :=
  extendScaleCoefficient (X.node.trans R.complete.oldNode) (exponentCoordinates p.before.m μ)

theorem physical_monomial (μ : FlagExponent p.before.m) :
    ∀ᶠ x in R.result.sourceFilter,
      p.before.field.monomial μ (R.physical x) / monomialValue R.result.field R.pair.width x =
      monomialValue R.result.field (R.transported μ - R.pair.width) x := by
  filter_upwards [R.physical_readings] with x hx
  have scale := hx.self_of_nhds.2.2.2.2
  have coord (j : Fin p.before.m) :
      R.result.field.scale x ((X.node.trans R.complete.oldNode) j) = p.before.field.scale (R.physical x) j :=
    scale j
  simp only [monomialValue, RealPacketField.monomial, transported, Pi.sub_apply, sub_mul,
    Finset.sum_sub_distrib, extendScaleCoefficient_sum, coord, ← Real.exp_sub]
  congr 1
  ring

/-- It suffices to compare the lower width to the transverse
one at the trial points. At arbitrary ordinary inputs the
difference between the two old monomials is smaller than the
new width, and the physical ratio is itself a monomial.
Source: `05-elimination.tex:295–304,387–400,818–834`. -/
theorem central_zero (formation : ScheduledPreparedFormationOn source)
    (member : p ∈ E.path) (solved : singleEquation p.instruction w)
    (regular : ScheduledTransverse p.before w) (tick : X.clock = p.index ∘ s)
    (form : ScheduledRatio r) (depth : 1 ≤ target)
    {μ : FlagExponent p.before.m} (pos : 0 < μ)
    {x : ℕ → Space (R.result.n+R.result.k)} (near : Tendsto x atTop R.result.sourceFilter)
    (small : Tendsto (fun a => p.before.field.monomial μ (R.central (x a)) /
      monomialValue R.result.field R.pair.width (x a)) atTop (𝓝 0)) :
    Tendsto (fun x => p.before.field.monomial μ (R.central x) /
      monomialValue R.result.field R.pair.width x) R.result.sourceFilter (𝓝 0) := by
  have diff := R.central_difference formation member solved regular tick form depth pos
  have eq := R.physical_monomial μ
  have sample := small.sub (diff.comp near)
  rw [sub_zero] at sample
  have full : Tendsto (monomialValue R.result.field (R.transported μ - R.pair.width))
      R.result.sourceFilter (𝓝 0) := by
    refine scheduled_monomial_zero R.pair.uncut near (sample.congr' ?_)
    filter_upwards [near.eventually eq] with a ha
    simp only [Function.comp_apply, sub_div, sub_sub_cancel]
    exact ha
  have add := diff.add full
  rw [add_zero] at add
  refine add.congr' ?_
  filter_upwards [eq] with x h
  rw [← h, sub_div, sub_add_cancel]

#print axioms central_difference
#print axioms physical_monomial
#print axioms central_zero

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
