import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCorrectedWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterDominant
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterJetClock
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterNormalized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReduced
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReducedUnit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRootRatio
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterSmallTotal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterSumBound
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterTopLimit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledQuotientPower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayCentralWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySeparation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Threshold
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The negligible lower sum on the full physical product -/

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


/-- The monomial is evaluated before the center equation.
The entire lower product, including independent record entries,
is tested before another lift.
Source: `05-elimination.tex:636–658,836–868,878–900`. -/
def Flat (μ : FlagExponent R.position.before.m) (M : ℕ) :=
  Tendsto (fun x => R.centerSum x /
    R.position.before.field.monomial μ (R.position.input x) ^ M) E.sourceFilter (𝓝 0)

namespace Independent

variable {R} {ρ : ℕ → ℝ} (U : R.Independent ρ)
    {order target : ℕ} (L : U.Lift order target)

set_option maxHeartbeats 1200000 in
theorem flat_ratio (formation : ScheduledPreparedFormationOn source) (depth : 1 ≤ target)
    {μ : FlagExponent R.position.before.m} (pos : 0 < μ) (eq : U.width = raiseExponent U.paired.node μ)
    {M : ℕ} (flat : R.Flat μ M) :
    Tendsto (fun x => R.centerSum (L.pair.input x) /
      monomialValue L.result.field L.pair.width x ^ M) L.result.sourceFilter (𝓝 0) := by
  have ratio := L.central_ratio formation R.member R.solved R.transverse U.aligned
    U.prepared.form depth pos (U.raised_width eq)
  unfold Flat at flat
  have old := flat.comp (L.pair.maps.tendsto_source L.pair.strict)
  have limit := old.mul (ratio.pow M)
  rw [zero_mul] at limit
  refine limit.congr fun x => ?_
  rw [Function.comp_apply, div_pow]
  exact div_mul_div_cancel₀ (pow_pos (Real.exp_pos _) _).ne'

end Independent

theorem negligible_power {ρ : ℕ → ℝ} (pos : ∀ a, 0 < ρ a)
    (visible : Visible (alongFloor V.width R.clock R.strict) ρ)
    (small : FloorNegligible V.width (scheduledSamples V.lower V.slot)) (M : ℕ) :
    ∀ᶠ j in atTop, |R.centerSum (E.anchors.point j)| ≤ ρ j ^ M := by
  obtain ⟨K, _, le⟩ := visible
  filter_upwards [le, R.strict.tendsto_atTop.eventually (small (K*M))] with a h cap
  rw [abs_of_pos (pos a)] at h
  rw [Real.norm_eq_abs, pow_mul] at cap
  rw [R.center_sum_hit]
  exact cap.trans (pow_le_pow_left₀ (pow_nonneg (V.width.positive _).le _) h _)

namespace Independent.Realized

variable {R} {ρ : ℕ → ℝ} {U : R.Independent ρ}
  {q N t order : ℕ} {W : Lower E R.position q} (J : U.Realized W N order t)

set_option maxHeartbeats 800000 in
/-- In a promotion above a negligible center the lower terms
disappear and the top term is a unit. The reference discrepancy
has already been absorbed at the same corrected hit.
Source: `05-elimination.tex:836–868`. -/
theorem flat_unit (formation : ScheduledPreparedFormationOn source)
    (uncut : H.endpoint.NoCut) (high : 1 < p) (large : p < (4*N+4+t)+4*N)
    (multiple : ∀ j, 1 ≤ j → j ≤ p → j ∣ l) (hl : 0 < l)
    {g : Space (n+1) → ℝ} (an : AnalyticAt ℝ g (Fin.append b u))
    (coeff : ∀ side, ((Y i).core.tree.array side).coeff 0 = realCoefficientGerm g an)
    (top : iteratedFDeriv ℝ p g (Fin.append b u) (fun _ => Pi.single (Fin.last n) 1) ≠ 0)
    (pos : ∀ a, 0 < ρ a) (tiny : Tendsto ρ atTop (𝓝 0))
    (visible : Visible (alongFloor V.width R.clock R.strict) ρ)
    (small : FloorNegligible V.width (scheduledSamples V.lower V.slot))
    (regular : U.prepared.ratio U.prepared.result.b ≠ 0)
    {μ : FlagExponent R.position.before.m} (positive : 0 < μ) (eq : U.width = raiseExponent U.paired.node μ)
    (flat : R.Flat μ (2*l)) :
    ∃ Z : J.Reduced, Z.limit.value J.correction.result.b ≠ 0 := by
  have bound := U.flat_ratio J.replay formation (by omega) positive eq flat
  have formed := U.form_of_small J.replay J.correction formation uncut high large multiple hl an coeff top bound
  have low : Tendsto (fun a => ρ a ^ 2 / ρ a) atTop (𝓝 0) :=
    tiny.congr fun a => by rw [sq, mul_div_cancel_right₀ _ (pos a).ne']
  have cap := R.negligible_power pos visible small (2*(2*l))
  obtain ⟨c, ne, lim⟩ := J.leading_limit formation pos high multiple hl regular
    (σ := fun a => ρ a ^ 2) (fun _ => sq_nonneg _) low (K := 1) le_rfl
    (cap.mono fun a h => by rw [one_mul, ← pow_mul]; exact h)
  obtain ⟨Z, read⟩ := J.reduced_unit ne lim formed
  exact ⟨Z, read.trans_ne ne⟩

end Independent.Realized

#print axioms Independent.flat_ratio
#print axioms negligible_power
#print axioms Independent.Realized.flat_unit

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
