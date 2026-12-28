import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonTransfer
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierUncut
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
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
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthRatio
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The current width on the two physical inputs -/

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



theorem physical_width {μ : FlagExponent p.before.m} (eq : ν = raiseExponent X.node μ) :
    ∀ᶠ x in R.result.sourceFilter,
      monomialValue R.result.field R.pair.width x = p.before.field.monomial μ (R.physical x) := by
  filter_upwards [R.pair.uncut.source_inside, R.physical_readings] with x hx h
  have read := h.self_of_nhds.2.2.2.2
  refine (R.width x hx).trans ((congrArg (fun η => D.field.monomial η (R.complete.map x)) eq).trans ?_)
  simp only [RealPacketField.monomial, raiseExponent, exponentCoordinates_ofCoordinates,
    extendScaleCoefficient_sum]
  exact congrArg (fun t : ℝ => Real.exp (-t)) (Finset.sum_congr rfl fun j _ =>
    congrArg (exponentCoordinates p.before.m μ j * ·)
      ((R.complete.current_scale _ hx _).symm.trans (read j)))

/-- The lower monomial and its current value on the replay have
ratio tending to one on the full product used for the real bound.
The displacement estimate uses the actual transverse equation.
Source: `05-elimination.tex:295–304,319–337,345–378,765–781`. -/
theorem central_ratio (formation : ScheduledPreparedFormationOn source)
    (member : p ∈ E.path) (solved : singleEquation p.instruction w)
    (regular : ScheduledTransverse p.before w) (tick : X.clock = p.index ∘ s)
    (form : ScheduledRatio r) (depth : 1 ≤ target)
    {μ : FlagExponent p.before.m} (pos : 0 < μ) (eq : ν = raiseExponent X.node μ) :
    Tendsto (fun x => p.before.field.monomial μ (R.central x) /
      monomialValue R.result.field R.pair.width x) R.result.sourceFilter (𝓝 1) := by
  obtain ⟨K, hK, gap⟩ := R.separation member solved regular tick form depth
  have uncut := E.chain.earlier_uncut R.pair.center p member
  refine Metric.tendsto_nhds.mpr fun ε hε => ScheduledPreparedEndpoint.source_of_sequences ?_
  intro t z ht near
  have actual := R.physical_source.map_near near ht
  have strict := (X.strict.comp R.strict).comp ht
  have atZ := near.tendsto_source ht
  have width := atZ.eventually (R.physical_width eq)
  have short : ∀ᶠ a in atTop, dist (R.central (z a)) (R.physical (z a)) ≤
      K * p.before.field.monomial μ (R.physical (z a)) := by
    filter_upwards [width, atZ.eventually gap] with a h pay
    rw [dist_comm, ← h]
    exact pay
  have fixed : ∀ᶠ a in atTop, ∀ i, R.central (z a) (Fin.natAdd p.before.n (p.before.oldFree i)) =
      R.physical (z a) (Fin.natAdd p.before.n (p.before.oldFree i)) :=
    (atZ.eventually (R.retained_values member)).mono fun _ h _ => (h.2 _).symm
  have lim := (actual.width_ratio strict uncut formation pos hK short fixed).2
  filter_upwards [width, (Metric.tendsto_nhds.mp lim ε hε)] with a h le
  rw [h]
  exact le

#print axioms physical_width
#print axioms central_ratio

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
