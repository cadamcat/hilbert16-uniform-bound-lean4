import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteBalancedFloor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionWeights
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAt
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledResidualDirection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledResidualRow
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.ResidualPartials
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.ResidualGraphTrace
/-! # The single nonzero inserted background derivative -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledPromotionReplay

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E : ScheduledPreparedEndpoint source} {r : ℕ} {O : OrdinaryFlag E.F r} {w : ℕ → ℝ}
  {R : ScheduledPromotionReplay E O w} {ξ : Fin (R.result.n + R.result.k)}

/-- In a nonterminal inserted row the added ordinary function is
constant. Source: `05-elimination.tex:138–155`. -/
theorem before_last (R : ScheduledPromotionReplay E O w) (uncut : E.NoCut)
    (prior : ScheduledRebasedStart R.extension R.result) :
    ∀ᶠ x in R.result.sourceFilter, ∀ i, i ∉ range R.extension.oldNode →
      i ∉ range R.extension.signature.freeNode →
      (∃ j, j ∉ range R.extension.oldNode ∧ i < j) → ∀ v,
        Target.backgroundPartial R.result.field.core x v (R.scaleIndex i) = 0 := by
  apply eventually_all.mpr
  intro i
  by_cases active : i ∉ range R.extension.oldNode ∧ i ∉ range R.extension.signature.freeNode ∧
      ∃ j, j ∉ range R.extension.oldNode ∧ i < j
  · have model := (R.residual.row i active.1 active.2.1).2 (Or.inr active.2.2)
    have reads := R.current_row_model uncut prior i active.1 active.2.1
      (g := fun _ => 0) analyticAt_const model
    filter_upwards [reads] with x eq _ _ _ v
    change (fun y => R.result.field.core.realBackgroundFunction y (R.scaleIndex i)) =ᶠ[𝓝 x]
      (fun _ => 0) at eq
    rw [Target.backgroundPartial, eq.fderiv_eq, fderiv_const_apply]
    rfl
  exact Eventually.of_forall fun _ h h' later => (active ⟨h, h', later⟩).elim

/-- If the final inserted row is dependent, its bounded residual is
precisely the new independent direction. Its derivative remains one
even when all its sampled values vanish.
Source: `05-elimination.tex:103–118,138–155`. -/
theorem Replacement.last (h : R.Replacement ξ) (uncut : E.NoCut)
    (prior : ScheduledRebasedStart R.extension R.result) :
    ∀ᶠ x in R.result.sourceFilter, ∀ i, i ∉ range R.extension.oldNode →
      i ∉ range R.extension.signature.freeNode →
      (∀ j, j ∉ range R.extension.oldNode → j ≤ i) →
        Target.backgroundPartial R.result.field.core x (Pi.single ξ 1) (R.scaleIndex i) = 1 := by
  apply eventually_all.mpr
  intro i
  by_cases active : i ∉ range R.extension.oldNode ∧ i ∉ range R.extension.signature.freeNode ∧
      ∀ j, j ∉ range R.extension.oldNode → j ≤ i
  · have noFree : R.residual.last = none := by
      cases choice : R.residual.last with
      | none => rfl
      | some j =>
        have fresh := (R.residual.graph.1 j).mpr choice
        have maximum := R.residual.graph.2.1 j choice i active.1
        exact (active.2.1 ⟨j, le_antisymm (active.2.2 _ fresh) maximum⟩).elim
    obtain ⟨j, coordinate⟩ : ∃ j, R.residual.ordinary = some j := by
      have present := R.residual.terminal.mp noFree
      cases choice : R.residual.ordinary with
      | none => exact (present choice).elim
      | some j => exact ⟨j, rfl⟩
    obtain ⟨c, model⟩ := (R.residual.row i active.1 active.2.1).1 j coordinate active.2.2
    have small := R.ordinary_before_retained j (R.residual.ordinaryFresh j coordinate)
    let l := Fin.castLE R.added_count ⟨j.val, small⟩
    have fresh := R.history.2.1.fresh (i := l) (by
      change j.val < R.result.n - E.n
      rw [R.size, Nat.add_sub_cancel]
      exact small)
    have reads := R.current_row_model uncut prior i active.1 active.2.1
      (g := fun y => c + y j) (analyticAt_const.add
        ((ContinuousLinearMap.proj j : Space R.extension.ordinaryCount →L[ℝ] ℝ).analyticAt _)) model
    filter_upwards [reads] with x eq _ _ _
    have same : (fun y => R.result.field.core.realBackgroundFunction y (R.scaleIndex i)) =ᶠ[𝓝 x]
        fun y => c + y ξ := by
      filter_upwards [eq] with y hy
      refine hy.trans ?_
      change c + R.rowInput y j = _
      rw [rowInput, dite_eq_left small, h.ordinary l fresh]
    have derivative := (hasFDerivAt_apply (𝕜 := ℝ) ξ x).const_add c
    rw [Target.backgroundPartial, same.fderiv_eq, derivative.fderiv]
    exact Pi.single_eq_same _ _
  exact Eventually.of_forall fun _ h h' last => (active ⟨h, h', last⟩).elim

#print axioms before_last
#print axioms Replacement.last

end Hilbert16.CleanRoom.Route.ScheduledPromotionReplay
