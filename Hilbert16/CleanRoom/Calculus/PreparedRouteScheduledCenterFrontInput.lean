import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAdjoinedReplay
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCorrectedWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterFit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterOpening
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterThickness
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterVariation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioTransfer
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayExtendColumns
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayExtraInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessOpening
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The ordinary thickness coordinate and its product with the width -/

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

variable {R} {ρ : ℕ → ℝ} (U : R.Independent ρ)

structure Front : Prop where
  size : U.input.n = 1 + R.position.before.n
  axis : ∃ i : Fin U.input.n, i.val = 0 ∧ U.parameter = Fin.castAdd U.input.k i ∧ ∀ x, U.factor x = x i

theorem Front.coordinate {U : R.Independent ρ} (front : U.Front) :
    ∃ j : Fin U.prepared.result.n, j.val < 0 + (U.input.n - R.position.before.n) ∧
      (∀ y ∈ U.prepared.result.field.core.realDomain,
        U.auxiliary y = y (Fin.castAdd U.prepared.result.k j)) ∧
      ∀ x, U.prepared.ratio x = x j := by
  obtain ⟨i, first, parameter, factor⟩ := front.axis
  let j := U.prepared.openInput.indexEquiv i
  have zero : j.val = 0 := (U.prepared.openInput.index_same _).trans first
  have size := front.size
  obtain ⟨_, _, z, _⟩ := R.transverse
  have := z.isLt
  refine ⟨j, by omega, ?_, fun x => factor _⟩
  intro y hy
  rw [auxiliary, parameter]
  exact U.prepared.openInput.ordinary y hy i j (by omega) (by omega)

end Independent

namespace Fit

variable {R} {ν : FlagExponent E.m} (F₁ : R.Fit ν 0) (O : F₁.Opening)
  (J : ScheduledCalibratedInput O.retest.result (O.retest.paired.slot (R.paired.slot V.widthSlot))
    (raiseExponent O.retest.paired.node (scheduledWidthExponent F₁.node ν l)) (fun x => 0 + x O.axis))

theorem front (ok : E.NoCut) : (F₁.independent O J ok).Front :=
  ⟨O.size, O.axis, O.first, rfl, fun _ => zero_add _⟩

end Fit

namespace Independent.Realized

variable {R} {ρ : ℕ → ℝ} {U : R.Independent ρ}
    {q N t order : ℕ} {ξ : Fin (E.n+E.k)} {S : Rows V q} {X : ScheduledParameterRows E q ξ}
    (J : U.Realized (R.parameterSquare S X) N order t)

set_option maxHeartbeats 1100000 in
theorem front_germs (front : U.Front) :
    ∃ j : Fin (J.correction.result.n+J.correction.result.k),
      (∀ a, J.initialDirection a j = 0) ∧
      ∀ᶠ x in J.correction.result.sourceFilter,
        (U.auxiliary ∘ J.replay.complete.map =ᶠ[𝓝 x] fun y => y j) ∧
        (U.exposed ∘ J.replay.complete.map =ᶠ[𝓝 x] fun y =>
          y j * J.correction.result.field.monomial J.exponent y) := by
  obtain ⟨i, lt, aux, ratio⟩ := front.coordinate
  obtain ⟨j, row, still⟩ := J.replay.extra_input (q := q) i lt
  refine ⟨Fin.castAdd J.replay.result.k j, fun a => still X.vary _, ?_⟩
  filter_upwards [J.uncut.source_inside] with x hx
  have near : ∀ᶠ y in 𝓝 x, y ∈ J.replay.result.field.core.realDomain :=
    J.correction.result.field.core.realDomain_open.mem_nhds hx
  constructor
  · exact near.mono fun y hy => (aux _ (J.replay.complete.admissible y hy)).trans (row y)
  · filter_upwards [near] with y hy
    refine (U.argument.coordinate _ (J.replay.complete.admissible y hy)).symm.trans ?_
    rw [J.replay.equation y hy, ratio]
    refine congrArg₂ (· * ·) (row y) ?_
    change _ = J.replay.result.field.monomial
      (exponentOfCoordinates J.replay.result.m J.replay.pair.width) y
    simp only [RealPacketField.monomial, exponentCoordinates_ofCoordinates, monomialValue]

end Independent.Realized

#print axioms Independent.Front.coordinate
#print axioms Fit.front
#print axioms Independent.Realized.front_germs

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
