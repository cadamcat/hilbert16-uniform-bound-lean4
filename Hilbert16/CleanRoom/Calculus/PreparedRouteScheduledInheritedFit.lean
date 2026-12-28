import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterRatio
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCharge
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConditioned
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterFit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterFlatUnit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterModerate
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterScale
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterSumBound
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterThickness
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredDemand
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredResponse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInheritedWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLowerBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFamily
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleExits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # The field tolerance and inverse cost before record accuracy -/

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

namespace Width

variable {J} {μ : FlagExponent I.position.before.m} (W : J.Width μ) (M : ℕ)

theorem fit (formation : ScheduledPreparedFormationOn source)
    (graph : E.GraphRecipe) (ok : E.NoCut) (family : ScheduledRetestFamily E)
    (high : 1 < p) (hl : 0 < l) (tiny : FloorNegligible V.width V.line.transverse) :
    Nonempty (R.Fit (W.exponent M) 0) :=
  R.fit formation family graph ok high hl _ (W.strict M hl) id strictMono_id 0 (W.small_input M hl tiny)

/-- The lower field tolerance is twice the common multiple
times the chosen thickness power. The comparison holds on the
entire independent product.
Source: `05-elimination.tex:636–658,870–898`. -/
theorem flat (ok : E.NoCut) (hl : 0 < l)
    (bound : R.Flat (raiseExponent J.g.node μ) ((M+1)*(2*l)))
    (F : R.Fit (W.exponent M) 0) : R.Flat (scheduledWidthExponent F.node (W.exponent M) l) (2*l) := by
  refine Tendsto.congr' ?_ bound
  filter_upwards [ok.source_inside] with x hx
  have eq := (F.width x hx).trans ((W.root M hl x).trans
    (congrArg (· ^ (M+1)) (W.read x hx)))
  exact congrArg (R.centerSum x / ·)
    ((pow_mul _ (M+1) (2*l)).trans (congrArg (· ^ (2*l)) eq.symm))

theorem price (hl : 0 < l) :
    ∀ᶠ j in atTop, Fit.baseWidth E (W.exponent M) l j ^ 2 ≤ J.ρ j := by
  have tiny := J.small.eventually (ge_mem_nhds (show (0:ℝ) < 1/4 by norm_num))
  have cap := (W.scale M hl).eventually (ge_mem_nhds (show (1:ℝ) < 2 by norm_num))
  filter_upwards [tiny, cap] with j low high
  have pos := J.positive j
  have x : 0 < Fit.baseWidth E (W.exponent M) l j := Real.rpow_pos_of_pos (Real.exp_pos _) _
  have small := (pow_le_pow_of_le_one pos.le (low.trans (by norm_num : (1:ℝ)/4 ≤ 1))
    (show 1 ≤ M+1 by omega)).trans_eq (pow_one _)
  have le := ((div_le_iff₀ (pow_pos pos _)).mp high).trans (mul_le_mul_of_nonneg_left small zero_le_two)
  refine (pow_le_pow_left₀ x.le le 2).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_left low pos.le]

variable {q N : ℕ} (S : Rows V q) (X : ScheduledParameterRows E q J.ξ)

theorem conditioned (hl : 0 < l) (prior : R.WithParameter S J.ξ J.ρ N) :
    (R.parameterSquare S X).Conditioned (Fit.baseWidth E (W.exponent M) l) (2*N) :=
  change_conditioning _ (R.conditioned_parameter S X prior)
    (Eventually.of_forall fun _ => Real.rpow_pos_of_pos (Real.exp_pos _) _) (W.price M hl)

theorem denominators (hl : 0 < l) (ok : E.NoCut) (old : R.PaidIn J.ρ) :
    R.Denominators (Fit.baseWidth E (W.exponent M) l) := by
  obtain ⟨β, K, cost, cap⟩ := old
  have prev := (R.denominators_of_charges ok cost).change (Eventually.of_forall J.positive) cap
  exact prev.change (Eventually.of_forall fun _ => Real.rpow_pos_of_pos (Real.exp_pos _) _) (W.price M hl)


end Width

end Terminal.Records

#print axioms Terminal.Records.Width.fit
#print axioms Terminal.Records.Width.flat
#print axioms Terminal.Records.Width.price
#print axioms Terminal.Records.Width.conditioned
#print axioms Terminal.Records.Width.denominators

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
