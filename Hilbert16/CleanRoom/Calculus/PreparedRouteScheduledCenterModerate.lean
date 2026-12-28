import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterTarget
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledModerateLine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledModerateSource
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReferenceLine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayInventory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceModerate
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixBalls
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Shift
import Hilbert16.CleanRoom.Square
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # Calibration of the earlier denominator estimates -/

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

/-- Bounds of the lower calculation use its own selected
samples. A negative power is charged only if it occurs after
the center equation.
Source: `05-elimination.tex:264–281,283–317,387–400`. -/
def Denominators (ρ : ℕ → ℝ) : Prop :=
  ∀ γ ∈ ScheduledReplayTail.inventory E R.position R.position.before.m,
    exponentOfCoordinates R.position.before.m γ < 0 →
      ∃ N : ℕ, ∀ᶠ a in atTop, ρ a ^ N ≤
        R.position.before.field.monomial (exponentOfCoordinates R.position.before.m (-γ))
          (R.position.input (E.anchors.point a))

namespace Independent

variable {R} {ρ : ℕ → ℝ} (U : R.Independent ρ)

/-- Transfer the lower denominator estimates to the chart of
the new substitution, at the exact physical points. This includes
promotion relative to the extended flag.
Source: `05-elimination.tex:156–173,283–304,387–400,818–849`. -/
theorem moderate (formation : ScheduledPreparedFormationOn source) (uncut : E.NoCut)
    (small : Tendsto ρ atTop (𝓝 0)) (positive : ∀ᶠ a in atTop, 0 < ρ a)
    {K : ℝ} (pos : 0 < K)
    (close : ∀ᶠ a in atTop, dist (U.reference (U.selected a)) (R.position.input (E.anchors.point (U.selected a))) ≤
      K * ρ (U.selected a))
    (denom : R.Denominators ρ) : U.Moderate := by
  intro γ used negative
  have neg := scheduled_order_of_extension U.paired.node γ negative
  obtain ⟨N, bounds⟩ := denom γ used neg
  have strict : 0 < exponentOfCoordinates R.position.before.m (-γ) := by
    rw [negate_order]
    exact neg_pos.mpr neg
  let f := U.selected ∘ U.sub
  have hf : StrictMono f := U.strict.comp U.same.strict
  let x (a : ℕ) := R.position.input (E.anchors.point (f a))
  have near : R.position.before.NearSamples (R.position.index ∘ f) x := fun r hr =>
    hf.tendsto_atTop.eventually ((E.chain.suffix_balls uncut R.position R.member).near_samples r hr)
  have fixed : ∀ᶠ a in atTop, ∀ j,
      U.reference (f a) (Fin.natAdd R.position.before.n (R.position.before.oldFree j)) =
        x a (Fin.natAdd R.position.before.n (R.position.before.oldFree j)) := by
    refine Eventually.of_forall fun a j => ?_
    have eq := congrFun ((U.projected (f a)).trans (R.project_target (f a)).symm)
      (Fin.natAdd (n+1) (free j))
    change R.paired.project _ (Fin.natAdd C.center.ambient.endpoint.n (C.center.ambient.endpoint.oldFree j)) =
      R.paired.project _ (Fin.natAdd C.center.ambient.endpoint.n (C.center.ambient.endpoint.oldFree j)) at eq
    simp only [ScheduledPreparedRetention.project, Fin.append_right, R.paired.originalFree] at eq
    exact eq.trans (R.paired.line_free _ _ _ _)
  obtain ⟨M, hM⟩ := scheduled_moderate_line (ρ := ρ ∘ f) (y := U.reference ∘ f)
    (w := fun a => U.input.field.monomial U.width (U.input.anchors.point a))
    formation U.old near (R.position.strict.comp hf) (small.comp hf.tendsto_atTop)
    (hf.tendsto_atTop.eventually positive) pos (U.same.strict.tendsto_atTop.eventually close)
    fixed
    strict (N := N) (hf.tendsto_atTop.eventually bounds) (Eventually.of_forall fun _ => Real.exp_pos _) U.limit
  refine scheduled_source_of_retained U.paired U.refined U.samples (N := M) ?_
  filter_upwards [hM] with a ha
  dsimp only
  rw [U.points]
  exact ha

end Independent

#print axioms Independent.moderate

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
