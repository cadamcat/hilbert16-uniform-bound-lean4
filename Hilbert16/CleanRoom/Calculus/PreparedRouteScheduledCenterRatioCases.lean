import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterRatio
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterWidthFloor
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConditioned
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterFit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterOutput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterSumBound
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterThickness
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleExits
import Hilbert16.CleanRoom.Calculus.PreparedRouteVisibleCenterScales
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Threshold
/-! # The numerical split at a visible lower center -/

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


namespace Output

variable {R} (Y₀ : R.Output)

theorem condition_floor (sees : Visible V.width (scheduledSamples V.lower V.slot)) :
    ∃ N, R.ConditionedAt Y₀.q (V.width.value ∘ R.clock) N := by
  obtain ⟨K, hK, bound⟩ := sees
  refine ⟨K * Y₀.power, Y₀.bound.change (Eventually.of_forall fun _ => V.width.positive _) ?_⟩
  filter_upwards [R.strict.tendsto_atTop.eventually bound] with a h
  rw [R.center_sum_hit]
  exact h

theorem visible_width (hl : 0 < l) (sees : Visible V.width (scheduledSamples V.lower V.slot)) :
    Visible (alongFloor V.width R.clock R.strict) (Fit.baseWidth E Y₀.exponent l) := by
  refine prepared_visible_of_bounded_power_quotient _ (fun a => R.centerSum (E.anchors.point a)) _
    (2*l) (by omega) (fun _ => Real.rpow_pos_of_pos (Real.exp_pos _) _) ?_ (Y₀.on_samples hl)
  obtain ⟨K, hK, bound⟩ := sees
  refine ⟨K, hK, ?_⟩
  filter_upwards [R.strict.tendsto_atTop.eventually bound] with a h
  rw [R.center_sum_hit]
  exact h

/-- Only the transverse floor permits an unbounded quotient.
Otherwise the inherited floor and visible lower monomial force
the signed quotient to zero. Source: `05-elimination.tex:741–767,818–834`. -/
theorem alternatives (formation : ScheduledPreparedFormationOn source) (high : 1 < p) (hl : 0 < l)
    (sees : Visible V.width (scheduledSamples V.lower V.slot))
    (floor : V.TransverseFloor ∨ FloorNegligible V.width V.line.transverse) :
    (∃ c : ℝ, Nonempty (R.Fit Y₀.exponent c)) ∨
      V.TransverseFloor ∧ Tendsto (fun a => Fit.baseWidth E Y₀.exponent l a / V.width.value (R.clock a))
        atTop (𝓝 0) := by
  let w (a : ℕ) := scheduledSamples V.ambient.endpoint V.widthSlot (R.clock a)
  let s := Fit.baseWidth E Y₀.exponent l
  have positive (a : ℕ) : 0 < s a := Real.rpow_pos_of_pos (Real.exp_pos _) _
  rcases floor with actual | small
  · rcases prepared_center_transverse_ratio_split w s positive with ⟨t, ht, c, limit⟩ | grows
    · exact Or.inl ⟨c, R.fit formation Y₀.family Y₀.graph Y₀.uncut high hl Y₀.exponent Y₀.positive t ht c limit⟩
    refine Or.inr ⟨actual, (tendsto_inv_atTop_zero.comp grows).congr fun a => ?_⟩
    have eq : V.width.value (R.clock a) = |w a| := (actual _).trans (V.ambient_width _)
    rw [Function.comp_apply, inv_div, eq]
  · have negligible : PreparedNumericallyNegligible (alongFloor V.width R.clock R.strict) w := by
      intro K
      filter_upwards [R.strict.tendsto_atTop.eventually (small K)] with a h
      rw [Real.norm_eq_abs] at h
      exact (V.ambient_width _).symm.trans_le h
    have zero := prepared_negligible_ratio_of_visible_width negligible positive (Y₀.visible_width hl sees)
    exact Or.inl ⟨0, R.fit formation Y₀.family Y₀.graph Y₀.uncut high hl Y₀.exponent Y₀.positive id strictMono_id 0 zero⟩

end Output

#print axioms Output.condition_floor
#print axioms Output.visible_width
#print axioms Output.alternatives

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
