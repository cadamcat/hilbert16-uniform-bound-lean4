import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterRatio
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterFit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterOpening
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRootRatio
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterSumBound
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterThickness
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessOpening
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.CenterTerms
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Lower derivative bounds at the replayed width -/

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


theorem total_formula (x : Space (n+1+k)) :
    total (Y := Y) (i := i) (p := p) (l := l) x =
      ((PacketFormula.base (0 : Fin 1) : PacketFormula 1 (n+1) m k).centerSum (Fin.last n) p l (p-1)).eval
        (fun _ => (Y i).value) (Y i).scale x := by
  simp only [total, eval_centerSum, eval_iterate_deriv, PacketFormula.eval]

theorem total_controls (multiple : ∀ j, 1 ≤ j → j ≤ p → j ∣ l) (hl : 0 < l)
    (x : Space (n+1+k)) {K σ : ℝ} (pos : 0 < σ) (large : 1 ≤ K)
    (bound : total (Y := Y) (i := i) (p := p) (l := l) x ≤ K * σ ^ (2*l)) :
    ∀ j < p-1, |ambientJet (List.replicate j (Fin.castAdd k (Fin.last n))) (Y i).value x| ≤
      K * σ ^ (p-j) := by
  rw [total_formula] at bound
  intro j hj
  let f : PacketFormula 1 (n+1) m k := .base 0
  exact f.derivative_le_of_center (Fin.last n) (inputs := fun _ => (Y i).value) (scales := (Y i).scale)
    multiple hl j hj x pos.le large bound

namespace Fit

variable {R} {ν : FlagExponent E.m} {c : ℝ} (U : R.Fit ν c) (O : U.Opening)
  (J : ScheduledCalibratedInput O.retest.result (O.retest.paired.slot (R.paired.slot V.widthSlot))
    (raiseExponent O.retest.paired.node (scheduledWidthExponent U.node ν l)) (fun x => c + x O.axis))
  (ok : E.NoCut) {order target : ℕ} (L : (U.independent O J ok).Lift order target)

private theorem transfer_ratio {A : Type} {F : Filter A} {j : ℕ} {a : ℝ} {f s w : A → ℝ}
    (unit : Tendsto (fun x => f x / s x ^ j) F (𝓝 a)) (pos : ∀ x, 0 < s x)
    (ratio : Tendsto (fun x => s x / w x) F (𝓝 1)) :
    Tendsto (fun x => f x / w x ^ j) F (𝓝 a) := by
  have limit := unit.mul (ratio.pow j)
  rw [one_pow, mul_one] at limit
  refine limit.congr fun x => ?_
  rw [div_pow, div_mul_div_cancel₀ (pow_pos (pos x) j).ne']

set_option maxHeartbeats 800000 in
theorem total_limit (formation : ScheduledPreparedFormationOn source) (depth : 1 ≤ target)
    {a : ℝ} (unit : Tendsto (fun x => R.centerSum x / preparedCenterRoot E.field ν l x ^ (2*l))
      E.sourceFilter (𝓝 a)) :
    Tendsto (fun x => R.centerSum (L.pair.input x) /
      monomialValue L.result.field L.pair.width x ^ (2*l)) L.result.sourceFilter (𝓝 a) := by
  exact transfer_ratio (f := R.centerSum ∘ L.pair.input)
    (s := preparedCenterRoot E.field ν l ∘ L.pair.input)
    (w := monomialValue L.result.field L.pair.width) (j := 2*l)
    (unit.comp (L.pair.maps.tendsto_source L.pair.strict))
    (fun _ => Real.rpow_pos_of_pos (Real.exp_pos _) _) (U.current_ratio O J ok L formation depth)

set_option maxHeartbeats 800000 in
/-- Bound every lower coefficient on the physical center with
the parameters of the replay held fixed. The same constant and
ordinary neighborhood work for all terms of the polynomial.
Source: `05-elimination.tex:737–767,777–790`. -/
theorem derivative_bounds (formation : ScheduledPreparedFormationOn source) (depth : 1 ≤ target)
    (multiple : ∀ j, 1 ≤ j → j ≤ p → j ∣ l) (hl : 0 < l)
    {a : ℝ} (unit : Tendsto (fun x => R.centerSum x / preparedCenterRoot E.field ν l x ^ (2*l))
      E.sourceFilter (𝓝 a)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ x in L.result.sourceFilter, ∀ j < p-1,
      |ambientJet (List.replicate j (Fin.castAdd k (Fin.last n))) (Y i).value
        (R.mark.input (L.pair.input x))| ≤ K * monomialValue L.result.field L.pair.width x ^ (p-j) := by
  let K := |a|+1
  have hk : 1 ≤ K := le_add_of_nonneg_left (abs_nonneg _)
  have limit := U.total_limit O J ok L formation depth unit
  refine ⟨K, hk, ?_⟩
  filter_upwards [limit.abs.eventually (ge_mem_nhds (lt_add_one _))] with x h
  have pos : 0 < monomialValue L.result.field L.pair.width x := Real.exp_pos _
  refine total_controls multiple hl _ pos hk ?_
  rw [abs_div, abs_of_pos (pow_pos pos _), div_le_iff₀ (pow_pos pos _)] at h
  exact (le_abs_self _).trans h

end Fit

#print axioms total_formula
#print axioms total_controls
#print axioms Fit.total_limit
#print axioms Fit.derivative_bounds

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
