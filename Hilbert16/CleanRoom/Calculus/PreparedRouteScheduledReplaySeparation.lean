import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonTransfer
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentDivisor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierUncut
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAllColumns
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleEquation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixEquation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseGap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Distance between the replayed input and the lower center -/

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



def central := p.input ∘ R.pair.input

theorem retained_values (member : p ∈ E.path) :
    ∀ᶠ x in R.result.sourceFilter,
      (∀ j : Fin p.before.n, j.val+1 < p.before.n →
        |R.physical x (Fin.castAdd p.before.k j) - R.central x (Fin.castAdd p.before.k j)| ≤
          monomialValue R.result.field R.pair.width x ^ target) ∧
      ∀ j : Fin p.before.k, R.physical x (Fin.natAdd p.before.n j) = R.central x (Fin.natAdd p.before.n j) := by
  filter_upwards [R.physical_jets, R.free_germ member, R.pair.uncut.source_inside] with x jets free hx
  refine ⟨?_, fun j => (X.free_input _ (R.complete.admissible _ hx) j).trans (free.self_of_nhds j)⟩
  intro j hj
  have bound := jets j hj 0 (Nat.zero_le _)
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at bound
  exact bound

theorem central_source (member : p ∈ E.path) :
    R.result.SendsBalls p.before R.central (p.index ∘ R.pair.clock) :=
  (E.chain.suffix_balls R.pair.center p member).comp R.pair.maps R.pair.strict

/-- At every independent ordinary input the complete displacement
costs one width power. Only the last ordinary position needs the
regular derivative estimate. All other displacements keep the
prescribed Taylor accuracy.
Source: `05-elimination.tex:319–337,345–378,765–781`. -/
theorem separation (member : p ∈ E.path) (solved : singleEquation p.instruction w)
    (regular : ScheduledTransverse p.before w) (tick : X.clock = p.index ∘ s)
    (form : ScheduledRatio r) (depth : 1 ≤ target) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ x in R.result.sourceFilter,
      dist (R.physical x) (R.central x) ≤ M * monomialValue R.result.field R.pair.width x := by
  have old := E.chain.earlier_uncut R.pair.center p member
  have lim := ((form.continuous.tendsto D.b).comp D.source_ordinary).abs.comp
    (R.sends.tendsto_source R.strict)
  have bound := lim.eventually (ge_mem_nhds (lt_add_one _))
  obtain ⟨δ, M, pos, hM, control⟩ := regular.control old (|r D.b|+1)
  have zero := (R.pair.maps.tendsto_source R.pair.strict).eventually R.pair.center.source_inside
  have small := (R.pair.uncut.monomial_zero R.pair.positive).eventually (ge_mem_nhds one_pos)
  have same : X.clock ∘ R.clock = p.index ∘ R.pair.clock := by rw [tick, R.indices]; rfl
  refine ⟨M, hM, ScheduledPreparedEndpoint.source_of_sequences ?_⟩
  intro t z ht near
  have actual := R.physical_source.map_near near ht
  rw [same] at actual
  have center := (R.central_source member).map_near near ht
  have on := near.tendsto_source ht
  filter_upwards [(p.strict.comp (R.pair.strict.comp ht)).tendsto_atTop.eventually control,
    actual _ pos, center _ pos, on.eventually (R.retained_values member), on.eventually R.physical_readings,
    on.eventually zero, on.eventually bound, on.eventually small] with a gap hx hy kept eq hit b one
  have hw : 0 < monomialValue R.result.field R.pair.width (z a) := Real.exp_pos _
  refine gap _ hx _ hy _ hw ?_ (fun j hj => (kept.1 j hj).trans (pow_le_of_le_one hw.le one
    (by omega : target ≠ 0))) kept.2
  have van : (p.before.slots w).value (R.central (z a)) = 0 :=
    E.chain.suffix_equation p member w solved _ hit
  dsimp only [Function.comp_apply]
  rw [van, sub_zero, eq.self_of_nhds.2.1, abs_mul, abs_of_pos hw]
  exact mul_le_mul_of_nonneg_right b hw.le

#print axioms retained_values
#print axioms central_source
#print axioms separation

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
