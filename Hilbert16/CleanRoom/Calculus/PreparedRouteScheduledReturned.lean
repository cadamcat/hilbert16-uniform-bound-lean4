import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterTarget
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFollowReference
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTerminalCopy
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTerminalEntry
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTerminalMonomial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTerminalSlope
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTerminalWidth
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Threshold
import Hilbert16.Retest.PrefixSupport
/-! # The earlier reference after the lower calculation -/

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


namespace Terminal.Promotion

variable {T₀ : Terminal V} {Q : T₀.Promotion} {I : Q.Earlier} {X : Realization I}

/-- The retained part of the earlier independent argument.
Additional ordinary entries can be present at this stage.
Source: `05-elimination.tex:836–861,946–968,984–1016`. -/
structure Returned (X : Realization I) (R : V.Past E) where
  t : ℕ → ℕ
  strict : StrictMono t
  clock : R.clock = T₀.clock ∘ Q.base.index ∘ X.s ∘ t
  g : ScheduledPreparedRetention I.position.before R.position.before
  pass : g.Passive
  reads : ∀ᶠ x in R.position.before.sourceFilter, ∀ᶠ y in 𝓝 x, g.AtPoint y
  project : ∀ y : Space (R.position.before.n+R.position.before.k), R.paired.project y = T₀.mark.paired.project (I.paired.project (g.project y))
  fresh : g.position I.parameter ∉ range R.paired.position

namespace Returned

variable {R} (J : Returned X R)

def ρ := Q.width ∘ X.s ∘ J.t
def η := J.g.position I.parameter
def μ := raiseExponent J.g.node (Q.μ (E := X.change.result) X.projection)
def r (x : Space R.position.before.n) := Q.ratio X.projection (x ∘ J.g.ordinary)

def ref (a : ℕ) := ScheduledWidthProjection.fill J.g (reference I (X.s (J.t a))) (R.target a)

theorem read_reference (a : ℕ) :
    J.g.project (J.ref a) = X.change.result.anchors.point (J.t a) :=
  (ScheduledWidthProjection.fill_project _ _ _).trans (X.points _).symm

theorem project_reference (a : ℕ) :
    R.paired.project (J.ref a) = V.ambient.endpoint.anchors.point (R.clock a) := by
  rw [J.project, J.read_reference, X.points, physical_reference, T₀.project_physical, J.clock]
  rfl

theorem width_pos (a : ℕ) : 0 < J.ρ a := Q.width_pos _

theorem width_small : Tendsto J.ρ atTop (𝓝 0) :=
  Q.width_small.comp (X.strict.comp J.strict).tendsto_atTop

theorem visible : Visible (alongFloor V.width R.clock R.strict) J.ρ := by
  have v := Q.width_visible.reindex _ (X.strict.comp J.strict)
  obtain ⟨K, pos, on⟩ := v
  refine ⟨K, pos, ?_⟩
  filter_upwards [on] with a ha
  change V.width.value (R.clock a) ^ K ≤ _
  rw [J.clock]
  exact ha

theorem target_bound (high : 1 < p) (floor : V.TransverseFloor) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ a in atTop, dist (R.target a) (R.position.input (E.anchors.point a)) ≤ L * J.ρ a := by
  obtain ⟨K, pos, on⟩ := R.target_bound high
  refine ⟨K * Q.factor, mul_pos pos Q.positive, ?_⟩
  filter_upwards [on] with a ha
  rw [mul_assoc, ρ, Function.comp_apply, Function.comp_apply, width, mul_div_cancel₀ _ Q.positive.ne']
  unfold scheduledSamples at ha
  rw [← V.ambient_width, ← floor, J.clock] at ha
  exact ha

theorem near (uncut : E.NoCut)
    (bound : ∀ᶠ a in atTop, dist (R.target a) (J.ref a) ≤ 1/2 * J.ρ a) :
    R.position.before.NearSamples R.position.index J.ref := by
  refine (R.near_target uncut).displaced ?_ (Eventually.of_forall fun a =>
    ScheduledWidthProjection.same_free R.paired ((J.project_reference a).trans (R.project_target a).symm))
  have small := J.width_small.const_mul (1/2)
  rw [mul_zero] at small
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (bound.mono fun a h => (dist_comm _ _).trans_le h) small

end Returned
end Terminal.Promotion

#print axioms Terminal.Promotion.Returned.read_reference
#print axioms Terminal.Promotion.Returned.project_reference
#print axioms Terminal.Promotion.Returned.width_pos
#print axioms Terminal.Promotion.Returned.width_small
#print axioms Terminal.Promotion.Returned.visible
#print axioms Terminal.Promotion.Returned.target_bound
#print axioms Terminal.Promotion.Returned.near

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
