import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCorrectedWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentDivisor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixBoxes
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledProductInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayImage
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayInvert
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySquareMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
/-! # Power bounds for the corrected chart on its physical image -/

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

private theorem correction_near {D : ScheduledPreparedEndpoint source} (Z : D.Correction) :
    D.NearSamples Z.index Z.result.anchors.point := by
  intro r hr
  filter_upwards [Z.small.eventually (ball_mem_nhds _ hr)] with a ha
  rw [Z.point]
  exact ⟨mem_ball.mpr (by rw [dist_eq_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.mp ha),
    fun i => add_eq_left.mpr (Z.fixed a i)⟩

theorem small : Tendsto J.value atTop (𝓝 0) := by
  have limit := (J.replay.pair.uncut.monomial_zero J.replay.pair.positive).comp
    ((correction_near J.correction).tendsto_source J.correction.strict)
  exact limit.congr fun a => (J.read a).symm

def physical (a : ℕ) := J.square.physicalSquare (J.correction.result.anchors.point a)

/-- The selected inverse and all its finite derivative bounds
are available on the image of the corrected square. The extra
source exponent can be fixed from earlier domain requirements.
Source: `05-elimination.tex:566–590,649–673,784–816`. -/
theorem image (formation : ScheduledPreparedFormationOn source) (k margin : ℕ) (request : 2 ≤ k) :
    ∃ (L : ℝ) (B : ℕ → ℝ), 1 ≤ L ∧ (∀ j, 0 < B j) ∧ ∀ᶠ a in atTop,
      Nonempty (ScheduledLocalInverse (J.physical a) (J.value a) (4*N+1) k margin L B) := by
  obtain ⟨L, _, inv⟩ := J.inverse formation
  obtain ⟨B, pos, on⟩ := J.square.image J.fixed J.correction.strict (correction_near J.correction)
    (ρ := J.value) (Eventually.of_forall fun _ => Real.exp_pos _) J.small inv k margin request
  exact ⟨max 1 L, B, le_max_left _ _, pos, on⟩

end Independent.Realized

#print axioms Independent.Realized.small
#print axioms Independent.Realized.image

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
