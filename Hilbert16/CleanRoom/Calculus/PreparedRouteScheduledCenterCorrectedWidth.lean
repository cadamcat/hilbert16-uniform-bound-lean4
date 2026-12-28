import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayComparisonInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayCorrectedWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDiscrepancy
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayEndpoint
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayInvert
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayWidthAgreement
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.Retest.PrefixSupport
/-! # The strict monomial and inverse at the exact physical sample -/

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

def selected := J.replay.pair.clock ∘ J.correction.index

theorem strict : StrictMono J.selected := J.replay.pair.strict.comp J.correction.strict

def exponent := exponentOfCoordinates J.correction.result.m J.replay.pair.width

theorem exponent_pos : 0 < J.exponent := J.replay.pair.positive

def value (a : ℕ) :=
  J.correction.result.field.monomial J.exponent (J.correction.result.anchors.point a)

theorem read (a : ℕ) :
    J.value a = monomialValue J.replay.result.field J.replay.pair.width (J.correction.result.anchors.point a) := by
  change J.replay.result.field.monomial (exponentOfCoordinates J.replay.result.m J.replay.pair.width)
    (J.correction.result.anchors.point a) = _
  simp only [RealPacketField.monomial, exponentCoordinates_ofCoordinates, monomialValue]

theorem ratio_trial (formation : ScheduledPreparedFormationOn source) :
    Tendsto (fun a => J.value a / J.replay.trialWidth (J.correction.index a)) atTop (𝓝 1) := by
  have ratio := J.square.corrected_ratio J.correction formation J.positive (fun a => (J.points a).2)
  exact ratio.congr fun a => congrArg (· / J.replay.trialWidth (J.correction.index a)) (J.read a).symm

/-- All width comparisons concern the same calibrated and then
corrected anchors. In particular the monomial used on the final
chart is strict and has ratio one to the prescribed numerical width.
Source: `05-elimination.tex:383–400,750–767,818–834`. -/
theorem ratio (formation : ScheduledPreparedFormationOn source) :
    Tendsto (fun a => J.value a / ρ (J.selected a)) atTop (𝓝 1) := by
  obtain ⟨_, _, limit⟩ := U.readings J.replay
  obtain ⟨ε, error⟩ := U.accurate_reference J.replay
  have near := (J.replay.calibrated_gap R.member U.prepared.form formation U.prepared.positive
    U.prepared.calibrated (by omega) error).1
  have aligned := (J.ratio_trial formation).mul ((near.mul limit).comp J.correction.strict.tendsto_atTop)
  rw [one_mul, one_mul] at aligned
  refine aligned.congr fun a => ?_
  have h : J.replay.referenceWidth (J.correction.index a) ≠ 0 := (Real.exp_pos _).ne'
  have k : J.replay.trialWidth (J.correction.index a) ≠ 0 := (Real.exp_pos _).ne'
  dsimp only [Function.comp_apply, selected]
  rw [div_mul_div_cancel₀ h, div_mul_div_cancel₀ k]

theorem inverse (formation : ScheduledPreparedFormationOn source) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ a in atTop,
      let L := J.square.jacobian (J.correction.result.anchors.point a)
      L.IsInvertible ∧ ‖L.inverse‖ ≤ B * (J.value a ^ (4*N+1))⁻¹ := by
  let h := 4*N+1
  have cost := J.positive
  refine ⟨J.cost * 2^h, by positivity, ?_⟩
  filter_upwards [(J.ratio_trial formation).eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 2))] with a le
  have pos : 0 < J.value a := Real.exp_pos _
  have actual : 0 < J.replay.trialWidth (J.correction.index a) := Real.exp_pos _
  have hit := (J.points a).2
  refine ⟨hit.regular, hit.inverse.trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ cost.le
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos pos _), inv_mul_le_iff₀ (pow_pos actual _)]
  change J.value a ^ h ≤ J.replay.trialWidth (J.correction.index a) ^ h * 2 ^ h
  rw [← mul_pow, mul_comm _ (2:ℝ)]
  exact pow_le_pow_left₀ pos.le ((div_le_iff₀ actual).mp le) _

end Independent.Realized

#print axioms Independent.Realized.strict
#print axioms Independent.Realized.exponent_pos
#print axioms Independent.Realized.read
#print axioms Independent.Realized.ratio_trial
#print axioms Independent.Realized.ratio
#print axioms Independent.Realized.inverse

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
