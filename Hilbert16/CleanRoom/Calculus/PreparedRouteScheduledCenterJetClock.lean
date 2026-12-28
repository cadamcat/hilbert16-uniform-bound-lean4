import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterJetLimits
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCorrectedWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterFront
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterSumBound
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioTransfer
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayEndpoint
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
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
import Hilbert16.CleanRoom.Multiplicity
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.EliminationCharts.SegmentTaylor
/-! # The polynomial jets at the selected physical hits -/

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

def atInput := V.line.clock ∘ R.clock ∘ J.selected

theorem atInput_strict : StrictMono J.atInput := V.line.strict.comp (R.strict.comp J.strict)

theorem atInput_point (a : ℕ) :
    R.paired.project (J.replay.physical (J.correction.result.anchors.point a)) = B.point (J.atInput a) :=
  (J.points a).1.trans ((V.line_hit _).symm.trans (V.line.actual _))

theorem transverse_limit :
    Tendsto (fun a => V.line.transverse (R.clock (J.selected a)) / J.value a)
      atTop (𝓝 (U.prepared.ratio U.prepared.result.b)) := by
  have on := J.correction.result.near_self.tendsto_source strictMono_id
  have inputs := (J.replay.corrected_inputs J.correction).comp on
  have lim := (U.prepared.form.continuous.tendsto U.prepared.result.b).comp
    (U.prepared.result.source_ordinary.comp inputs)
  refine lim.congr' ?_
  filter_upwards [on.eventually (at_actual (R := R) J.replay J.correction)] with a h
  have pos : 0 < J.value a := Real.exp_pos _
  apply (eq_div_iff pos.ne').mpr
  have eq := h.self_of_nhds
  rw [J.atInput_point, ← J.read] at eq
  exact eq.symm

theorem normalized_limit (formation : ScheduledPreparedFormationOn source) (pos : ∀ a, 0 < ρ a)
    {v : ℝ} (unit : Tendsto (fun a => R.centerSum (E.anchors.point a) / ρ a ^ (2*l)) atTop (𝓝 v)) :
    Tendsto (fun a => C.samples (V.selected (R.clock (J.selected a))) / J.value a ^ (2*l))
      atTop (𝓝 v) := by
  have change := (J.ratio formation).inv₀ one_ne_zero
  rw [inv_one] at change
  have lim := (unit.comp J.strict.tendsto_atTop).mul (change.pow (2*l))
  rw [one_pow, mul_one] at lim
  refine lim.congr fun a => ?_
  simp only [Function.comp_apply, inv_div, div_pow]
  rw [div_mul_div_cancel₀ (pow_pos (pos _) _).ne', R.center_sum_hit]
  rfl

/-- The nonzero lower term and the full physical jets use
the actual corrected monomial and one common selection.
Source: `05-elimination.tex:737–767,777–802`. -/
theorem jet_clock (formation : ScheduledPreparedFormationOn source) (pos : ∀ a, 0 < ρ a)
    (high : 1 < p) (multiple : ∀ e, 1 ≤ e → e ≤ p → e ∣ l) (positive : 0 < l)
    {v : ℝ} (nz : v ≠ 0)
    (unit : Tendsto (fun a => R.centerSum (E.anchors.point a) / ρ a ^ (2*l)) atTop (𝓝 v)) :
    let ξ := Fin.castAdd k (Fin.last n)
    let u₀ := U.prepared.ratio U.prepared.result.b
    ∃ (s : ℕ → ℕ) (_ : StrictMono s) (top : ℝ) (γ : ℕ → ℝ),
      top ≠ 0 ∧ (∃ i < p-1, γ i ≠ 0) ∧
      Tendsto (fun a => ambientJet (List.replicate p ξ) (Y i).value (B.point (J.atInput (s a))))
        atTop (𝓝 top) ∧
      ∀ j < p, Tendsto (fun a => (top⁻¹)^j * ambientJet (List.replicate j ξ) (Y i).value
        (B.point (J.atInput (s a))) / J.value (s a) ^ (p-j)) atTop
        (𝓝 (((Polynomial.derivative^[j]) (VisibleCenter.polynomial p top top⁻¹ γ)).eval u₀)) :=
  V.line.selected_physical_jet_limits high multiple positive (R.clock ∘ J.selected)
    (R.strict.comp J.strict) J.value (fun _ => Real.exp_pos _) nz (J.normalized_limit formation pos unit)
    J.transverse_limit

#print axioms atInput_strict
#print axioms atInput_point
#print axioms transverse_limit
#print axioms normalized_limit
#print axioms jet_clock

end Independent.Realized

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
