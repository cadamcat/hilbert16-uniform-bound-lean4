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
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterDegree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterExternalRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterFlatUnit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterIndependent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReduced
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterTarget
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledQuotientPower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAllColumns
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDirect
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayExternal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLower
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
/-! # The visible change after a deferred lower calculation -/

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


namespace Independent.Realized

variable {R} {ρ : ℕ → ℝ} {U : R.Independent ρ}
  {q N t order : ℕ} {W : Lower E R.position q} (J : U.Realized W N order t)

/-- The promoted parameter was already inserted before the
lower calculation. The final replay consumes no further input.
Source: `05-elimination.tex:836–868,984–1016`. -/
theorem degree_same (same : U.input.n + U.input.k = R.position.before.n + R.position.before.k) :
    J.correction.result.n = E.n ∧ J.correction.result.k = E.k := by
  have ord : R.position.before.n ≤ U.input.n := by
    change U.change.result.n ≤ U.input.n
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding U.paired.ordinary
  have free : R.position.before.k ≤ U.input.k := by
    change U.change.result.k ≤ U.input.k
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding U.paired.free.toEmbedding
  have old := (scheduled_suffix_free R.member).1
  have size : J.correction.result.n = 0 + (U.input.n - R.position.before.n) + E.n := J.replay.size
  rw [J.free_count, size]
  omega

end Independent.Realized

namespace Independent

variable {R} {ρ : ℕ → ℝ} (U : R.Independent ρ)
  {q N : ℕ} (W : Lower E R.position q) (Y₁ : W.External)

set_option maxHeartbeats 1200000 in
/-- Finish the visible promotion at the prescribed physical
point. The field tolerance is twice the common multiple. Inverse
and reference losses determine the later record accuracy.
Source: `05-elimination.tex:836–868`. -/
theorem lift_external (laws : ScheduledPreparedRouteLaws source) (uncut : H.endpoint.NoCut)
    (graph : E.GraphRecipe) (ok : E.NoCut) (moderate : U.Moderate)
    (reach : Covers (R := R) W) (conditioned : W.Conditioned ρ N)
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
    (inserted : U.parameter ∈ range U.paired.position)
    (axis : U.prepared.direction U.parameter (Fin.castAdd U.prepared.result.k U.argument.axis) = 0)
    (physical : ∀ i, U.prepared.direction U.parameter (row U.argument (W.rows i)) = 0)
    (record : Y₁.Accurate (fun i => U.prepared.direction U.parameter (row U.argument i)) ρ (4*N+4+(p+1)))
    {K : ℝ} (nonneg : 0 ≤ K)
    (bound : ∀ᶠ j in atTop, dist (R.target j) (U.reference j) ≤ K * ρ j ^ ((4*N+4+(p+1))+4*N)) :
    ∃ Z : R.Lift, Z.reduced.limit.value Z.result.b ≠ 0 := by
  obtain ⟨J⟩ := U.realize_external W Y₁ laws uncut graph ok moderate reach conditioned p (p+1)
    (by omega) inserted axis physical record nonneg bound
  obtain ⟨lower, nz⟩ := J.flat_unit laws.formation uncut high (by omega)
    multiple hl an coeff top pos tiny visible small regular positive eq flat
  obtain ⟨nEq, kEq⟩ := J.degree_same same
  exact ⟨⟨ρ, pos, tiny, visible, U, q, N, W, reach, J, lower, nEq.le.trans degree,
    (congrArg₂ Nat.add nEq kEq).trans size⟩, nz⟩

end Independent

#print axioms Independent.Realized.degree_same
#print axioms Independent.lift_external

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
