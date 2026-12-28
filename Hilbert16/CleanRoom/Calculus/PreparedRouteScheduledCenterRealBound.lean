import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalFromReading
import Hilbert16.CleanRoom.Calculus.PreparedRouteOrdinaryTaylorTracks
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterFront
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterSides
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterTracks
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonTransfer
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentDivisor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorAccuracy
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The uniform quotient bound at the current transverse width -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {b : Space n} {u : Space 1}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d + 1)} {p l : ℕ} {C : ScheduledEvenCenter H i p l}
  {E : ScheduledPreparedEndpoint source} {V : C.VisibleCall} (R : V.Past E)

open Hilbert16.FlagSequences ScheduledComparedLift

variable {R} {D : ScheduledPreparedEndpoint source} {extra order target : ℕ}
  {X : ScheduledTransverseInput R.position.before D (R.paired.slot V.widthSlot) extra}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {s : ℕ → ℕ}
  (L : ScheduledComparedLift E D R.position X ν r s order target)



theorem actual_size (form : ScheduledRatio r) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ᶠ x in L.result.sourceFilter,
      |ambientJet (List.replicate (p-1) (Fin.castAdd k (Fin.last n))) (Y i).value
        (R.paired.project (L.physical x))| ≤ B₀ * monomialValue L.result.field L.pair.width x := by
  have maps := L.physical_source.tendsto_source (X.strict.comp L.strict)
  have limit := ((form.continuous.tendsto D.b).comp D.source_ordinary).abs.comp
    (L.sends.tendsto_source L.strict)
  refine ⟨|r D.b|+1, by positivity, ?_⟩
  filter_upwards [maps.eventually R.readings, L.physical_readings,
    limit.eventually (ge_mem_nhds (lt_add_one _))] with x old current bound
  have h := old.self_of_nhds
  have eq := (read_front V _ h.original).symm.trans
    ((h.value V.widthSlot).symm.trans current.self_of_nhds.2.1)
  have pos : 0 < monomialValue L.result.field L.pair.width x := Real.exp_pos _
  rw [eq, abs_mul, abs_of_pos pos]
  exact mul_le_mul_of_nonneg_right bound pos.le

set_option maxHeartbeats 600000 in
/-- Uniform Taylor control is applied at the variable physical
input, with the original free entries fixed along the transverse
segment. Both the center and the replayed input may depend on
the selected ordinary parameters.
Source: `05-elimination.tex:737–767,777–790`. -/
theorem real_bound (uncut : H.endpoint.NoCut) (tick : X.clock = R.position.index ∘ s)
    (form : ScheduledRatio r) (high : 1 < p) (large : p < target)
    {g : Space (n+1) → ℝ} (an : AnalyticAt ℝ g (Fin.append b u))
    (coeff : ∀ side, ((Y i).core.tree.array side).coeff 0 = realCoefficientGerm g an)
    (top : iteratedFDeriv ℝ p g (Fin.append b u) (fun _ => Pi.single (Fin.last n) 1) ≠ 0)
    {K : ℝ} (hK : 0 < K)
    (lower : ∀ᶠ x in L.result.sourceFilter, ∀ j < p-1,
      |ambientJet (List.replicate j (Fin.castAdd k (Fin.last n))) (Y i).value
        (R.mark.input (L.pair.input x))| ≤ K * monomialValue L.result.field L.pair.width x ^ (p-j)) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ x in L.result.sourceFilter,
      |(Y i).value (R.paired.project (L.physical x)) / monomialValue L.result.field L.pair.width x ^ p| ≤ M := by
  obtain ⟨B₀, pos, front⟩ := actual_size (R := R) L form
  have limit := selected_directional_jet_tendsto_frozen (B := B) (H.rawReady.1.complex i)
    (H.rawReady.2.2.1 i) (fun _ _ => rfl) (H.solverReady.2.1 i) an coeff (Fin.last n) p
    B.point id strictMono_id B.ordinary_converges (fun _ => rfl)
  obtain ⟨M, hM, bound⟩ := prepared_ordinary_taylor_bound_tracks (B := B) (H.rawReady.1.complex i)
    (H.rawReady.2.2.1 i) (H.solverReady.2.1 i) (Fin.last n) p target high large top limit B₀ K pos hK
  refine ⟨M, hM, ScheduledPreparedEndpoint.source_of_sequences ?_⟩
  intro t z ht near
  have test := near.tendsto_source ht
  have center := R.center_near L.pair.center (L.pair.strict.comp ht) (L.pair.maps.map_near near ht)
  have along := V.line.strict.comp (R.strict.comp (L.pair.strict.comp ht))
  have gap := (L.pair.maps.tendsto_source L.pair.strict).eventually (R.at_center L.pair.center)
  have other := test.eventually (sides (R := R) L)
  let σ := monomialValue L.result.field L.pair.width
  have decay := (L.pair.uncut.monomial_zero L.pair.positive).comp test
  have jump := (displacement (R := R) L tick form (by omega)).comp test
  exact bound (R.mark.input ∘ L.pair.input ∘ z) (R.paired.project ∘ L.physical ∘ z) _
    (σ ∘ z) (center.tracks along) ((center.tendsto_source along).eventually uncut.source_inside)
    (other.mono fun _ h => h.1) jump decay (Eventually.of_forall fun _ => Real.exp_pos _)
    ((test.eventually gap).mono fun _ h => h.self_of_nhds) (test.eventually front)
    (test.eventually lower) (other.mono fun _ h => h.2)

#print axioms actual_size
#print axioms real_bound

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
