import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterActive
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterBoundedLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterFlatLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterFlatUnit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterModerate
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReduced
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterTarget
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterEntry
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledQuotientPower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAllColumns
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDirect
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayExternal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLowerBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Threshold
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Applying the lower record and inverse estimates at promotion -/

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


namespace Independent

variable {R} {ρ : ℕ → ℝ} (U : R.Independent ρ) {q N : ℕ} (S : Rows V q)
    {ξ : Fin (E.n+E.k)} {η : Fin (R.position.before.n+R.position.before.k)}

theorem parameter_moderate (formation : ScheduledPreparedFormationOn source) (ok : E.NoCut)
    (tiny : Tendsto ρ atTop (𝓝 0)) {K : ℝ} (pos : 0 < K)
    (close : ∀ᶠ j in atTop, dist (R.target j) (R.position.input (E.anchors.point j)) ≤ K * ρ j)
    (denom : R.Denominators ρ) : U.Moderate := by
  refine U.moderate formation ok tiny (U.discrepancy.mono fun _ h => h.1)
    (show 0 < 1/2+K by positivity) ?_ denom
  filter_upwards [U.strict.tendsto_atTop.eventually (U.discrepancy.and close)] with a h
  rw [add_mul]
  have first := (dist_comm _ _).trans_le h.1.2
  exact (dist_triangle _ (R.target (U.selected a)) _).trans (add_le_add first h.2)

set_option maxHeartbeats 1500000 in
/-- The selected exogenous input is already present in the
lower chart. Its counterpart at the earlier equation is disjoint
from the physical rows, including the transverse axis.
Source: `05-elimination.tex:836–868`. -/
theorem finish_promotion (laws : ScheduledPreparedRouteLaws source) (uncut : H.endpoint.NoCut)
    (graph : E.GraphRecipe) (ok : E.NoCut)
    (denom : R.Denominators ρ) (conditioned : R.WithParameter S ξ ρ N)
    (degree : E.n ≤ n+1) (size : E.n + E.k = n + k + 1)
    (same : U.input.n + U.input.k = R.position.before.n + R.position.before.k)
    (high : 1 < p) (multiple : ∀ j, 1 ≤ j → j ≤ p → j ∣ l) (hl : 0 < l)
    {g : Space (n+1) → ℝ} (an : AnalyticAt ℝ g (Fin.append b u))
    (coeff : ∀ side, ((Y i).core.tree.array side).coeff 0 = realCoefficientGerm g an)
    (top : iteratedFDeriv ℝ p g (Fin.append b u) (fun _ => Pi.single (Fin.last n) 1) ≠ 0)
    (pos : ∀ a, 0 < ρ a) (tiny : Tendsto ρ atTop (𝓝 0))
    (visible : Visible (alongFloor V.width R.clock R.strict) ρ)
    (small : FloorNegligible V.width (scheduledSamples V.lower V.slot))
    (regular : U.prepared.ratio U.prepared.result.b ≠ 0)
    {μ : FlagExponent R.position.before.m} (positive : 0 < μ) (eq : U.width = raiseExponent U.paired.node μ)
    (flat : R.Flat μ (2*l))
    (index : U.parameter = U.paired.position η) (new : η ∉ range R.paired.position)
    (active : ∀ i, ξ ≠ Fin.natAdd E.n (E.oldFree i)) (count : q + 1 + k₀ = E.n + E.k)
    (record : R.Response S ξ (Pi.single η 1) ρ (4*N+4+(p+1)))
    {K : ℝ} (nonneg : 0 ≤ K)
    (bound : ∀ᶠ j in atTop, dist (R.target j) (U.reference j) ≤ K * ρ j ^ ((4*N+4+(p+1))+4*N))
    {L : ℝ} (large : 0 < L)
    (close : ∀ᶠ j in atTop, dist (R.target j) (R.position.input (E.anchors.point j)) ≤ L * ρ j) :
    ∃ Z : R.Lift, Z.reduced.limit.value Z.result.b ≠ 0 := by
  obtain ⟨X⟩ := ScheduledParameterRows.exists_rows (E := E) active count
  have moderate := U.parameter_moderate laws.formation ok tiny large close denom
  have fixed := R.conditioned_parameter S X conditioned
  have tangent := R.accurate_parameter S X conditioned (Pi.single η 1) record
  rw [← U.parameter_entry index] at tangent
  refine U.lift_external _ (R.parameterColumn S X) laws uncut graph ok moderate (R.covers_parameter S X)
    fixed degree size same high multiple hl an coeff top pos tiny visible small regular positive eq flat
    ⟨η, index.symm⟩ (U.parameter_axis index new) ?_ tangent nonneg bound
  intro j
  refine (congrFun (U.parameter_entry index) (R.paired.position (S.pick j))).trans ?_
  exact Pi.single_eq_of_ne (fun h => new ⟨S.pick j, h⟩) _

end Independent

#print axioms Independent.parameter_moderate
#print axioms Independent.finish_promotion

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
