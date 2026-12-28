import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.ReplayTrackSteps
import Hilbert16.CleanRoom.SolveAnchor
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
/-! # The inserted independent variables on the center graph

Insert exactly the coordinates of the later center hit. These
coordinates converge to the declared center, and selecting the
common inputs after insertion recovers the entire graph point.
Source: `05-elimination.tex:254–269,319–332,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {N K N' K' q : ℕ}

theorem insert_graphState (x : Space ((N + q) + K)) :
    passiveInputInsert N q K (passiveInputProjection N q K x) (Stage.graphState x) = x := by
  funext j
  induction j using Fin.addCases with
  | left j =>
    induction j using Fin.addCases <;>
      simp [passiveInputInsert, passiveInputProjection, passiveInputIndex, Stage.graphState]
  | right j => simp [passiveInputInsert, passiveInputProjection, passiveInputIndex]

theorem Tracks.graphState {b : Space N} {v : Space q} {a x : ℕ → Space ((N + q) + K)}
    {s : ℕ → ℕ} (h : Tracks a (Fin.append b v) x s) :
    Tendsto (Stage.graphState ∘ x) atTop (𝓝 v) := by
  refine tendsto_pi_nhds.mpr fun j => ?_
  have step := tendsto_pi_nhds.mp h.2.1 (Fin.natAdd N j)
  rw [Fin.append_right] at step
  exact step

theorem select_insert_graphState (σ : Fin N → Fin N') (τ : Fin K → Fin K')
    (x : Space ((N + q) + K)) (y : Space (N' + K'))
    (aligned : select σ τ y = passiveInputProjection N q K x) :
    select (passiveSigma σ q) τ (passiveInputInsert N' q K' y (Stage.graphState x)) = x := by
  rw [select_passiveInsert, aligned, insert_graphState]

#print axioms insert_graphState
#print axioms Tracks.graphState
#print axioms select_insert_graphState

end Hilbert16.CleanRoom
