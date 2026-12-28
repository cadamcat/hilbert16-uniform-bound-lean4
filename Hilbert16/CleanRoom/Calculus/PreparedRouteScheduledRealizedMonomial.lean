import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredDemand
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredResponse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredVisit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierUncut
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledLaterWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRealizedInputs
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthRatio
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # A strict monomial on the returned chart -/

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


namespace Terminal.Records

variable {T₀ : Terminal V} {D : T₀.Supply} {I : T₀.Occurrence D}
    {R} (J : Records I R)

theorem choose_exponent (I : T₀.Occurrence D) :
    ∃ μ : FlagExponent I.position.before.m, 0 < μ ∧
      HEq (exponentCoordinates I.position.before.m μ) (exponentCoordinates D.chart.m D.exponent) := by
  obtain ⟨_, _, _, _, start, _⟩ := D.chart.chain.suffix_map _ I.member
  have count := I.position.before.chain.initial_signature
  rw [start] at count
  have size := count.1.symm.trans D.chart.chain.initial_signature.1
  suffices same : ∀ {a b : ℕ}, a = b → ∀ ν : FlagExponent b, 0 < ν →
      ∃ μ : FlagExponent a, 0 < μ ∧ HEq (exponentCoordinates a μ) (exponentCoordinates b ν) from
    same size D.exponent D.order
  rintro a b rfl ν pos
  exact ⟨ν, pos, HEq.rfl⟩

variable {μ : FlagExponent I.position.before.m}

theorem initial_limit (pos : 0 < μ)
    (same : HEq (exponentCoordinates I.position.before.m μ) (exponentCoordinates D.chart.m D.exponent)) :
    Tendsto (fun a => I.position.before.field.monomial μ (J.initial a) / J.ρ a) atTop (𝓝 1) := by
  obtain ⟨ν, _, read, eq⟩ := scheduled_later_width (E := D.chart) I.position I.member pos
  have h : ν = D.exponent := by
    have coeff := eq_of_heq (eq.symm.trans same)
    rw [← exponentOfCoordinates_coordinates _ ν, coeff, exponentOfCoordinates_coordinates]
  subst ν
  refine (D.ratio.comp J.strict.tendsto_atTop).congr fun a => ?_
  exact congrArg (· / J.ρ a) (read _ (D.chart.anchors.admissible (J.index a)))

theorem realized_limit (formation : ScheduledPreparedFormationOn source) (pos : 0 < μ)
    (same : HEq (exponentCoordinates I.position.before.m μ) (exponentCoordinates D.chart.m D.exponent))
    {a : ℕ} (depth : 1 ≤ a) (accuracy : J.Accurate a) :
    Tendsto (fun b => I.position.before.field.monomial μ (J.realized b) / J.ρ b) atTop (𝓝 1) := by
  have low := J.initial_limit pos same
  obtain ⟨K, hK, close⟩ := J.close depth accuracy
  have gap : ∀ᶠ b in atTop, dist (J.realized b) (J.initial b) ≤
      (K*2)*I.position.before.field.monomial μ (J.initial b) := by
    filter_upwards [close, low.eventually (le_mem_nhds (half_lt_self one_pos))] with b h le
    rw [mul_assoc]
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hK.le)
    calc
      J.ρ b = 2 * (1/2 * J.ρ b) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((le_div_iff₀ (J.positive b)).mp le) zero_le_two
  have ok := D.chart.chain.earlier_uncut (uncut_chart D) I.position I.member
  have ratio := J.initial_near.width_ratio (I.position.strict.comp J.grows) ok formation pos
    (mul_pos hK zero_lt_two) gap J.frozen
  have both := ratio.2.mul low
  rw [one_mul] at both
  exact both.congr fun b => div_mul_div_cancel₀ (Real.exp_pos _).ne'

/-- The monomial used for the next thickness agrees on the
entire lower product with the earlier realized width. Its
numerical comparison is at the selected physical hits.
Source: `05-elimination.tex:636–658,870–898,984–1016`. -/
theorem later (formation : ScheduledPreparedFormationOn source) (ok : E.NoCut) (pos : 0 < μ)
    (same : HEq (exponentCoordinates I.position.before.m μ) (exponentCoordinates D.chart.m D.exponent))
    {a : ℕ} (depth : 1 ≤ a) (accuracy : J.Accurate a) :
    ∃ ν : FlagExponent E.m, 0 < ν ∧
      (∀ x ∈ E.field.core.realDomain, E.field.monomial ν x =
        R.position.before.field.monomial (raiseExponent J.g.node μ) (R.position.input x)) ∧
      Tendsto (fun b => E.field.monomial ν (E.anchors.point b) / J.ρ b) atTop (𝓝 1) := by
  have positive := raiseExponent_strictMono J.g.node pos
  change raiseExponentAdd J.g.node 0 < _ at positive
  rw [map_zero] at positive
  obtain ⟨ν, high, read, _⟩ := scheduled_later_width (E := E) R.position R.member positive
  refine ⟨ν, high, read, (J.realized_limit formation pos same depth accuracy).congr' ?_⟩
  have atInput := (E.chain.suffix_balls ok R.position R.member).near_samples.tendsto_source R.position.strict
  filter_upwards [atInput.eventually J.reads] with b h
  exact congrArg (· / J.ρ b) ((read _ (E.anchors.admissible b)).trans (h.self_of_nhds.monomial μ)).symm


end Terminal.Records

#print axioms Terminal.Records.choose_exponent
#print axioms Terminal.Records.initial_limit
#print axioms Terminal.Records.realized_limit
#print axioms Terminal.Records.later

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
