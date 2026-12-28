import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
/-! # The retained input maps on the adjacent ordinary changes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

theorem select_passiveInput {n N k K q : ℕ} (σ : Fin n → Fin N) (τ : Fin k → Fin K)
    (x : Space ((N+q)+K)) :
    select σ τ (passiveInputProjection N q K x) =
      passiveInputProjection n q k (select (passiveSigma σ q) τ x) := by
  funext j
  induction j using Fin.addCases with
  | left j =>
    simp [select,selectIndex,coordinateSelector_apply,passiveInputProjection,passiveInputIndex,passiveSigma]
  | right j =>
    simp [select,selectIndex,coordinateSelector_apply,passiveInputProjection,passiveInputIndex]

theorem select_insert_zero {n N k K : ℕ} (σ : Fin n → Fin N) (τ : Fin k → Fin K)
    (x : Space (N+K)) :
    select (passiveSigma σ 1) τ (Move.insert N K x) = Move.insert n k (select σ τ x) := by
  funext j
  induction j using Fin.addCases with
  | left j =>
    rw [select_ordinary]
    unfold Move.insert
    rw [Fin.append_left,Fin.append_left]
    induction j using Fin.lastCases with
    | last =>
      have idx : passiveSigma σ 1 (Fin.last n) = Fin.last N := by
        change passiveSigma σ 1 (Fin.natAdd n (0 : Fin 1)) = _
        rw [passiveSigma,Fin.addCases_right]
        rfl
      rw [idx,Fin.snoc_last,Fin.snoc_last]
    | cast j =>
      have idx : passiveSigma σ 1 j.castSucc = (σ j).castSucc := by
        change passiveSigma σ 1 (Fin.castAdd 1 j) = Fin.castAdd 1 (σ j)
        simp [passiveSigma]
      rw [idx,Fin.snoc_castSucc,Fin.snoc_castSucc,select_ordinary]
  | right j => simp [select,selectIndex,coordinateSelector_apply,Move.insert]

#print axioms select_passiveInput
#print axioms select_insert_zero

end Hilbert16.CleanRoom
