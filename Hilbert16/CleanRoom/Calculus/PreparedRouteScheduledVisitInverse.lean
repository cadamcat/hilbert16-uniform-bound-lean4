import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRequest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredDemand
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredResponse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredVisit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveTangent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPhysicalInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLowerBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleActive
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledVisitRecords
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
/-! # The physical inverse after a passive retest -/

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


namespace Terminal.Visit

open ContinuousLinearMap

variable {R} {i : Fin (E.d+1)} {h : R.Request i V.width.value}
    {D : (at_active h).Supply} {I : (at_active h).Occurrence D} (J : Visit I)
    {q N : ℕ} (S : Rows V q)

def index := D.base.index ∘ D.s ∘ J.t

theorem strict_index : StrictMono J.index := D.base.strict.comp (D.strict.comp J.strict)

theorem projection (a : ℕ) :
    D.paired.project (J.result.anchors.point a) = E.anchors.point (J.index a) :=
  (D.samples.hit _).trans (D.kept _)

theorem observation :
    ∀ᶠ a in atTop, ∀ v, fderiv ℝ (J.past.observe S) (J.result.anchors.point a) v =
      fderiv ℝ (R.observe S) (E.anchors.point (J.index a)) (D.paired.project v) := by
  have old := D.base.uncut h.uncut
  have read := I.read old (uncut_chart D)
  have late := (D.chart.near_self.tendsto_source strictMono_id).eventually read
  filter_upwards [(D.strict.comp J.strict).tendsto_atTop.eventually late] with a on
  let L : Space (J.result.n+J.result.k) →L[ℝ] Space (E.n+E.k) := coordinateSelector D.paired.position
  have hit : L (J.result.anchors.point a) = E.anchors.point (J.index a) := by
    have eq := J.projection a
    rwa [D.paired.project_eq] at eq
  have agree : J.past.observe S =ᶠ[𝓝 (J.result.anchors.point a)] R.observe S ∘ L := by
    filter_upwards [on] with y eq
    rw [D.paired.project_eq] at eq
    exact congrArg (coordinateSelector (𝕜 := ℝ) S.pick) eq
  have smooth : DifferentiableAt ℝ (R.observe S) (L (J.result.anchors.point a)) := by
    rw [hit]
    exact R.observe_smooth S _
  rw [agree.fderiv_eq, fderiv_comp _ smooth L.differentiableAt, hit, L.fderiv, D.paired.project_eq]
  exact fun _ => rfl

theorem price : ∀ᶠ a in atTop, J.records.ρ a ^ 2 ≤ V.width.value (R.clock (J.index a)) := by
  filter_upwards [J.records.small.eventually (ge_mem_nhds D.positive)] with a le
  rw [sq]
  refine (mul_le_mul_of_nonneg_left le (J.records.positive a).le).trans_eq ?_
  exact div_mul_cancel₀ _ D.positive.ne'

set_option maxHeartbeats 1000000 in
/-- Solve the old physical square and fill the new coordinate
by zero. The same inverse estimate works for every accuracy.
Source: `05-elimination.tex:636–658,687–705,836–861`. -/
theorem inverse (X : ScheduledActiveRows E q)
    (bound : (R.square S X.vary X.unit X.frozen).Conditioned (V.width.value ∘ R.clock) N) :
    J.past.WithParameter S J.records.ξ J.records.ρ (2*N) := by
  obtain ⟨K, pos, on⟩ := bound
  refine ⟨K, pos, ?_⟩
  filter_upwards [J.strict_index.tendsto_atTop.eventually on, J.price, J.observation S] with a old le read
  refine ⟨J.records.positive a, fun v => ?_⟩
  rw [R.square_jacobian] at old
  let A := fderiv ℝ (R.observe S) (E.anchors.point (J.index a)) ∘L X.vary
  let z := A.inverse v
  obtain ⟨d, held, zero, eq, norm⟩ :=
    ScheduledWidthProjection.hold D.paired D.extra (v := X.vary z) (X.frozen z)
  refine ⟨d, held, zero, (read d).trans ?_, ?_⟩
  · rw [eq]
    exact old.2.1.self_apply_inverse v
  · have inv : ‖A.inverse‖ ≤ K * (J.records.ρ a ^ (2*N))⁻¹ := by
      rw [pow_mul]
      exact old.2.2.trans (mul_le_mul_of_nonneg_left
        (inv_anti₀ (pow_pos (pow_pos (J.records.positive a) _) _) (pow_le_pow_left₀
          (pow_pos (J.records.positive a) _).le le N)) pos.le)
    exact norm.trans (((X.vary.le_of_opNorm_le X.unit _).trans_eq (one_mul _)).trans
      (A.inverse.le_of_opNorm_le inv _))

end Terminal.Visit

#print axioms Terminal.Visit.strict_index
#print axioms Terminal.Visit.projection
#print axioms Terminal.Visit.observation
#print axioms Terminal.Visit.price
#print axioms Terminal.Visit.inverse

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
