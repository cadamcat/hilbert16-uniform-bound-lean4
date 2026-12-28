import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.PairedRootBounds
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.PowerMovePrefix
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrialGeometry
/-! # The shift at a regular equation in a replay

At the erased anchor the center root gives the old input exactly.
The error estimate for the actual solved root thus gives the entire
displacement in the earlier chart, with every free input unchanged.
Source: `05-elimination.tex:319–332,528–573`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {TU : Type} {MU NU KU dU q : ℕ} {GU : FlagSignature MU KU} {bU : Space NU}
  {u : Space q} {YU : Fin (dU + 1) → RealPacketField TU GU (NU + q) (Fin.append bU u)}
  {idx : Fin q → Fin (dU + 1)} {readyU : Stage.SolverReady YU} {regU : Stage.Regular YU idx}
  {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {bW : Space NW}
  {YW : Fin (dW + 1) → RealPacketField TW GW (NW + q) (Fin.append bW u)}
  {idxW : Fin q → Fin (dW + 1)} {readyW : Stage.SolverReady YW} {regW : Stage.Regular YW idxW}

theorem paired_root_move (JW : Stage.Solution YW idxW readyW regW)
    (JU : Stage.Solution YU idx readyU regU) (σ : Fin NU → Fin NW) (τ : Fin KU → Fin KW)
    {k₁ : ℕ} (free : Fin k₁ → Fin KW) (B : PacketRegimeWitness (YW 0).core)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    {α : ℕ → Space (NW + KW)} (erased : ∀ i, α i = eraseGraphState (B.point (s i)))
    {ρ : ℕ → ℝ} {pw budget A : ℕ} (hA : pw < A) (reserve : 2 + A ≤ budget)
    (lim : Tendsto ρ atTop (𝓝 0)) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (zero : ∀ᶠ i in atTop, ∀ j, (YU (idx j)).value (select (passiveSigma σ q) τ (B.point i)) = 0)
    (roomW : RoomIn B.point ρ pw (frozenSlice free B.point) (YW 0).core.realDomain)
    (roomU : RoomIn B.point ρ pw (frozenSlice free B.point)
      (select (passiveSigma σ q) τ ⁻¹' (YU 0).core.realDomain))
    (fields : ∀ o a, o + a ≤ budget → ∀ j,
      NearIn B.point ρ pw (frozenSlice free B.point) o a
        (fun _ => (YW (idxW j)).value)
        (fun _ => (YU (idx j)).value ∘ select (passiveSigma σ q) τ) ∧
      GrowIn B.point ρ pw (frozenSlice free B.point) o 0
        (fun _ => (YU (idx j)).value ∘ select (passiveSigma σ q) τ))
    (solvedW : RoomIn α (ρ ∘ s) pw (frozenSlice free α) (JW.scalar 0).core.realDomain)
    (solvedU : RoomIn α (ρ ∘ s) pw (frozenSlice free α)
      (select σ τ ⁻¹' (JU.scalar 0).core.realDomain)) :
    PowerMove (B.point ∘ s) (JW.input ∘ α) (ρ ∘ s) pw := by
  obtain ⟨c, L, K, hc, _, _, bound⟩ :=
    paired_root_bounds JW JU σ τ free B hs erased hA reserve lim unit zero
      roomW roomU fields solvedW solvedU
  refine PowerMove.of_power hA (lim.comp hs)
    (hs.eventually (unit.mono fun _ h => h.1)) (K := K) ?_
  filter_upwards [bound, hs.eventually unit] with i hi hu
  have inside : α i ∈ region α (ρ ∘ s) pw (frozenSlice free α) c i :=
    ⟨mem_ball_self (mul_pos hc (pow_pos hu.1 _)), frozenSlice_anchor _ _ _⟩
  obtain ⟨close, gap⟩ := hi _ inside
  rw [dist_self, mul_zero] at close
  have center := dist_le_zero.mp close
  let v := JU.2.1.value (select σ τ (α i))
  have step := graph_trial_dist (α i) v (JW.2.1.value (α i) - v)
  rw [add_sub_cancel, show realOrdinaryGraphInput (α i) v = B.point (s i) from center] at step
  exact step.trans gap

#print axioms paired_root_move

end Hilbert16.CleanRoom
