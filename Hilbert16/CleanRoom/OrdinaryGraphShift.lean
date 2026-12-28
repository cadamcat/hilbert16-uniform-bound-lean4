import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.OrdinaryGraphMove
import Hilbert16.CleanRoom.OrdinaryImplicit
import Hilbert16.CleanRoom.OrdinaryJetsValue
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionRoom
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.SolveFrozen
import Hilbert16.CleanRoom.SolvedPrefix
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.TrialGeometry
/-! # Recentring the independent tests at the old solution

The unknown on the new graph is a trial argument for the
old system at the selected source. Its residual moves the
trial point to the old graph by less than the radius of
the independent tests. Free coordinates are unchanged.
Source: `04-calculus.tex:675–687,943–953`,
`05-elimination.tex:319–332,439–493,528–573`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem PowerMove.grow {n k l pw order loss : ℕ} {u v : ℕ → Space (n + k)}
    {free : Fin l → Fin k} {ρ : ℕ → ℝ} {f : ℕ → Space (n + k) → ℝ}
    (h : PowerMove u v ρ pw) (fixed : ∀ᶠ i in atTop, v i ∈ frozenSlice free u i)
    (old : GrowIn u ρ pw (frozenSlice free u) order loss f) :
    GrowIn v ρ pw (frozenSlice free v) order loss f := by
  obtain ⟨c, K, hc, hK, ev⟩ := old
  refine ⟨c / 2, K, half_pos hc, hK, ?_⟩
  filter_upwards [h.slices fixed hc, ev] with i hi ho x hx
  exact ho x (hi hx)

theorem graph_dist_selected {n n' k k' q : ℕ} (σ : Fin n → Fin n') (τ : Fin k → Fin k')
    (x : Space (n' + k')) (v u : Space q) :
    dist (realOrdinaryGraphInput x v) (realOrdinaryGraphInput x u) ≤
      dist (realOrdinaryGraphInput (select σ τ x) v) (realOrdinaryGraphInput (select σ τ x) u) := by
  have move := graph_trial_dist x u (v - u)
  rw [add_sub_cancel] at move
  refine move.trans ?_
  rw [← dist_eq_norm]
  refine (dist_pi_le_iff dist_nonneg).mpr fun j => ?_
  have step := dist_le_pi_dist (realOrdinaryGraphInput (select σ τ x) v)
    (realOrdinaryGraphInput (select σ τ x) u) (Fin.castAdd k (Fin.natAdd n j))
  simpa only [realOrdinaryGraphInput, Fin.append_left, Fin.append_right] using step

variable {TU : Type} {MU NU KU dU q : ℕ} {GU : FlagSignature MU KU} {bU : Space NU}
  {u : Space q} {YU : Fin (dU + 1) → RealPacketField TU GU (NU + q) (Fin.append bU u)}
  {idx : Fin q → Fin (dU + 1)} {readyU : Stage.SolverReady YU} {regU : Stage.Regular YU idx}
  {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {bW : Space NW}
  {YW : Fin (dW + 1) → RealPacketField TW GW (NW + q) (Fin.append bW u)}
  {idxW : Fin q → Fin (dW + 1)} {readyW : Stage.SolverReady YW} {regW : Stage.Regular YW idxW}

theorem graph_shift (JW : Stage.Solution YW idxW readyW regW)
    (JU : Stage.Solution YU idx readyU regU) (σ : Fin NU → Fin NW) (τ : Fin KU → Fin KW)
    {α : ℕ → Space (NW + KW)} {pw : ℕ} {ρ : ℕ → ℝ}
    {a : ℕ → Space ((NU + q) + KU)} {s : ℕ → ℕ}
    (lim : Tendsto ρ atTop (𝓝 0)) (pos : ∀ᶠ i in atTop, 0 < ρ i)
    (track : Tracks a (Fin.append bU u) (select (passiveSigma σ q) τ ∘ JW.input ∘ α) s)
    (inside : ∀ᶠ i in atTop, select (passiveSigma σ q) τ (JW.input (α i)) ∈ (YU 0).core.realDomain)
    (solvedW : ∀ᶠ i in atTop, α i ∈ (JW.scalar 0).core.realDomain)
    (solvedU : ∀ᶠ i in atTop, select σ τ (α i) ∈ (JU.scalar 0).core.realDomain)
    (fields : ∀ j, NearIn (JW.input ∘ α) ρ pw (frozenSlice id (JW.input ∘ α)) 0 (pw + 1 + 1)
      (fun _ => (YW (idxW j)).value) (fun _ => (YU (idx j)).value ∘ select (passiveSigma σ q) τ)) :
    PowerMove (JW.input ∘ α)
      (fun i => realOrdinaryGraphInput (α i) (JU.2.1.value (select σ τ (α i)))) ρ pw := by
  let x := select (passiveSigma σ q) τ ∘ JW.input ∘ α
  have selectEq (i) : x i = realOrdinaryGraphInput (select σ τ (α i)) (JW.2.1.value (α i)) :=
    select_graphInput _ _ _ _
  have erase (i) : eraseGraphState (x i) = select σ τ (α i) := by
    rw [selectEq, erase_graphInput]
  have dom : ∀ᶠ i in atTop, eraseGraphState (x i) ∈ (JU.scalar 0).core.realDomain := by
    simp only [erase]
    exact solvedU
  have bound := eventually_all.mpr fun j => (fields j).center_bound lim pos (frozenSlice_anchor _ _)
  have residual : ∀ᶠ i in atTop, ‖(fun j => (YU (idx j)).value (x i) : Space q)‖ ≤
      1 * ρ i ^ (pw + 1) := by
    filter_upwards [bound, solvedW, pos] with i hi hW hp
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (pow_nonneg hp.le _)).mpr fun j => ?_
    have hj : ‖(YW (idxW j)).value (JW.input (α i)) - (YU (idx j)).value (x i)‖ ≤
        ρ i ^ (pw + 1) := hi j
    rwa [JW.equations_zero hW j, zero_sub, norm_neg] at hj
  have step := JU.ordinary_graph_move lim pos track inside dom residual
  intro c hc
  filter_upwards [step c hc] with i hi
  change dist (JU.input (eraseGraphState (x i))) (x i) < _ at hi
  rw [erase, selectEq] at hi
  exact (graph_dist_selected σ τ (α i) _ (JW.2.1.value (α i))).trans_lt hi

#print axioms PowerMove.grow
#print axioms graph_dist_selected
#print axioms graph_shift

end Hilbert16.CleanRoom
