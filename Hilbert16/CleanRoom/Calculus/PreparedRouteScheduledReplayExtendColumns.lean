import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonTransfer
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayComparisonInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Root
/-! # Extending independent directions by the prescribed direct variation -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledReplayPair

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

variable (R : ScheduledReplayPair D E)

open ContinuousLinearMap

variable {q : ℕ} (J : Space q × ℝ →L[ℝ] Space (D.n+D.k)) (d : Space (E.n+E.k))

open Classical in
/-- The selected block receives the old variation. At every added
input the direct parameter gives the specified variation.
Source: `05-elimination.tex:233–245,333–345,367–381`. -/
def extendDirections : Space q × ℝ →L[ℝ] Space (E.n+E.k) :=
  ContinuousLinearMap.pi fun i =>
    if h : i ∈ range (selectIndex R.ordinary R.free) then
      (ContinuousLinearMap.proj h.choose : Space (D.n+D.k) →L[ℝ] ℝ) ∘L J
    else d i • snd ℝ (Space q) ℝ

theorem extended (v : Space q × ℝ) : R.input (R.extendDirections J d v) = J v := by
  classical
  funext i
  have h : selectIndex R.ordinary R.free i ∈ range (selectIndex R.ordinary R.free) := ⟨i, rfl⟩
  have eq := selectIndex_injective R.ordinary.injective R.free.injective h.choose_spec
  change R.extendDirections J d v (selectIndex R.ordinary R.free i) = J v i
  simp only [extendDirections, ContinuousLinearMap.pi_apply, h, dite_true, eq]
  rfl

theorem unselected (v : Space q × ℝ) (i : Fin (E.n+E.k)) (fresh : i ∉ range (selectIndex R.ordinary R.free)) :
    R.extendDirections J d v i = v.2 * d i := by
  classical
  simp only [extendDirections, ContinuousLinearMap.pi_apply, fresh, dite_false, smul_apply, smul_eq_mul]
  exact mul_comm (d i) v.2

theorem unit_extension (unit : ‖J‖ ≤ 1) (bound : ‖d‖ ≤ 1) : ‖R.extendDirections J d‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun i => ?_
  by_cases kept : i ∈ range (selectIndex R.ordinary R.free)
  · obtain ⟨l, rfl⟩ := kept
    change ‖R.input (R.extendDirections J d v) l‖ ≤ ‖v‖
    rw [R.extended]
    exact (norm_le_pi_norm _ _).trans ((J.le_of_opNorm_le unit v).trans_eq (one_mul _))
  · rw [R.unselected J d _ _ kept, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((norm_le_pi_norm d i).trans bound)).trans
      (le_max_right _ _)

theorem extension_frozen (fixed : ∀ v i, J v (Fin.natAdd D.n (D.oldFree i)) = 0)
    (v : Space q × ℝ) (i : Fin k) :
    R.extendDirections J d v (Fin.natAdd E.n (E.oldFree i)) = 0 := by
  obtain ⟨j, eq⟩ := R.frozen_covered i
  rw [← eq, ← select_free R.ordinary R.free (R.extendDirections J d v) (D.oldFree j)]
  exact (congrFun (R.extended J d v) _).trans (fixed v j)

#print axioms extended
#print axioms unselected
#print axioms unit_extension
#print axioms extension_frozen

end Hilbert16.CleanRoom.Route.ScheduledReplayPair
