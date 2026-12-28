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
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.GraphReadings
import Hilbert16.CleanRoom.OrdinaryGraphShift
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.SolveAnchor
import Hilbert16.CleanRoom.SolveFrozen
import Hilbert16.CleanRoom.SolveStage
import Hilbert16.CleanRoom.SolvedPrefix
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
/-! # The estimates on both graphs over ordinary variations

Start with the argument on the graph of the new system.
Replace its unknown by the value of the old branch, use the
same equations on a smaller ball, and then read the slots
and the earlier inputs on the two implicit graphs.
Source: `05-elimination.tex:319–332,439–493,528–573`. -/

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

set_option maxHeartbeats 2400000 in
theorem ordinary_graph_readings (JW : Stage.Solution YW idxW readyW regW)
    (JU : Stage.Solution YU idx readyU regU) (σ : Fin NU → Fin NW) (τ : Fin KU → Fin KW)
    (ι : Fin (dU + 1) → Fin (dW + 1)) (hidx : ∀ l, idxW l = ι (idx l))
    {α : ℕ → Space (NW + KW)} {pw budget small : ℕ} {ρ : ℕ → ℝ}
    {a : ℕ → Space ((NU + q) + KU)} {s t : ℕ → ℕ}
    (reserve : small + pw + 3 ≤ budget) (lim : Tendsto ρ atTop (𝓝 0))
    (units : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (track : Tracks a (Fin.append bU u) (select (passiveSigma σ q) τ ∘ JW.input ∘ α) s)
    (old : Tracks a (Fin.append bU u) (JU.input ∘ select σ τ ∘ α) t)
    (solvedW : RoomIn α ρ pw (frozenSlice id α) (JW.scalar 0).core.realDomain)
    (solvedU : RoomIn α ρ pw (frozenSlice id α) (select σ τ ⁻¹' (JU.scalar 0).core.realDomain)) :
    let x := JW.input ∘ α
    let pre := select (passiveSigma σ q) τ
    RoomIn x ρ pw (frozenSlice id x) (YW 0).core.realDomain →
    RoomIn x ρ pw (frozenSlice id x) (pre ⁻¹' (YU 0).core.realDomain) →
    (∀ o a, o + a ≤ budget → ∀ i,
      NearIn x ρ pw (frozenSlice id x) o a (fun _ => (YW (ι i)).value) (fun _ => (YU i).value ∘ pre) ∧
      GrowIn x ρ pw (frozenSlice id x) o 0 (fun _ => (YU i).value ∘ pre)) →
    (∀ o a, o + a ≤ small → ∀ i,
      NearIn α ρ pw (frozenSlice id α) o a (fun _ => (JW.scalar (ι i)).value)
        (fun _ => (JU.scalar i).value ∘ select σ τ) ∧
      GrowIn α ρ pw (frozenSlice id α) o 0 (fun _ => (JU.scalar i).value ∘ select σ τ)) ∧
    ∀ o a, o + a ≤ small →
      ∀ (fW : Space ((NW + q) + KW) → ℝ) (fU : Space ((NU + q) + KU) → ℝ),
      NearIn x ρ pw (frozenSlice id x) o (max a (pw + 1)) (fun _ => fW) (fun _ => fU ∘ pre) →
      GrowIn x ρ pw (frozenSlice id x) (o + 2) 0 (fun _ => fU ∘ pre) →
      NearIn α ρ pw (frozenSlice id α) o a (fun _ => fW ∘ JW.input)
        (fun _ => fU ∘ JU.input ∘ select σ τ) := by
  intro x pre roomW roomU slots
  let v (i) := JU.2.1.value (select σ τ (α i))
  let z (i) := realOrdinaryGraphInput (α i) (v i)
  have pos := units.mono fun _ hi => hi.1
  have insideW := solvedW.centers (frozenSlice_anchor _ _) pos
  have insideU := solvedU.centers (frozenSlice_anchor _ _) pos
  have admitted := roomU.centers (frozenSlice_anchor _ _) pos
  have shift : PowerMove x z ρ pw := by
    refine graph_shift JW JU σ τ lim pos track admitted insideW insideU ?_
    intro j
    rw [hidx j]
    exact (slots 0 (pw + 1 + 1) (by omega) (idx j)).1
  have fixed : ∀ᶠ i in atTop, z i ∈ frozenSlice id x i := by
    refine Eventually.of_forall fun i j => ?_
    simp only [x, z, Function.comp_apply, Stage.Solution.input, realOrdinaryGraphInput, Fin.append_right]
  have hv : Tendsto v atTop (𝓝 u) := by
    have eq (i) : Stage.graphState ((JU.input ∘ select σ τ ∘ α) i) = v i := by
      funext j
      simp only [Stage.graphState, v, Function.comp_apply, Stage.Solution.input, realOrdinaryGraphInput,
        Fin.append_left, Fin.append_right]
    simpa only [eq] using graphState_tendsto old.2.1
  have graph : ∀ᶠ i in atTop, ∀ j, (YU (idx j)).value (pre (z i)) = 0 := by
    filter_upwards [insideU] with i hi j
    rw [show pre (z i) = JU.input (select σ τ (α i)) from select_graphInput _ _ _ _]
    exact JU.equations_zero hi j
  obtain ⟨solved, read⟩ := graph_readings JW JU σ τ ι hidx reserve lim units hv graph solvedW solvedU
    (shift.room fixed roomW) (shift.room fixed roomU) (by
      intro o A fit i
      exact ⟨shift.near fixed (slots o A fit i).1, shift.grow fixed (slots o A fit i).2⟩)
  exact ⟨solved, fun o A fit fW fU near grow =>
    read o A fit fW fU (shift.near fixed near) (shift.grow fixed grow)⟩

#print axioms ordinary_graph_readings

end Hilbert16.CleanRoom
