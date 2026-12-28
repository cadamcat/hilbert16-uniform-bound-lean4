import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.CompareAdmit
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.OpeningSides
import Hilbert16.CleanRoom.OrdinaryGrowth
import Hilbert16.CleanRoom.PairedRootBounds
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionTools
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.SectionRoom
import Hilbert16.CleanRoom.SolveAnchor
import Hilbert16.CleanRoom.SolveFieldsNear
import Hilbert16.CleanRoom.SolveFrozen
import Hilbert16.CleanRoom.SolveGraphs
import Hilbert16.CleanRoom.SolveSlotNear
import Hilbert16.CleanRoom.SolveStage
import Hilbert16.CleanRoom.SolveStageCore
import Hilbert16.CleanRoom.SolvedPrefix
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # Reading a scalar comparison on the two implicit graphs

The scalar can be a component of the earlier input map. Its center
reading is composed with the selection before solving, so the two
graphs are compared in the same independent coordinates. The bounds
needed from the systems concern only the defining slots.
Source: `05-elimination.tex:264–269,319–332,528–573`. -/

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

theorem paired_read_near (JW : Stage.Solution YW idxW readyW regW)
    (JU : Stage.Solution YU idx readyU regU) (σ : Fin NU → Fin NW) (τ : Fin KU → Fin KW)
    {k₁ : ℕ} (free : Fin k₁ → Fin KW) (B : PacketRegimeWitness (YW 0).core)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    {α : ℕ → Space (NW + KW)} (erased : ∀ i, α i = eraseGraphState (B.point (s i)))
    {ρ : ℕ → ℝ} {pw budget order A : ℕ} (hA : pw < A) (reserve : order + 2 + A ≤ budget)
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
      (select σ τ ⁻¹' (JU.scalar 0).core.realDomain))
    {fW : Space ((NW + q) + KW) → ℝ} {fU : Space ((NU + q) + KU) → ℝ}
    (read : NearIn B.point ρ pw (frozenSlice free B.point) order A
      (fun _ => fW) (fun _ => fU ∘ select (passiveSigma σ q) τ))
    (control : GrowIn B.point ρ pw (frozenSlice free B.point) (order + 2) 0
      (fun _ => fU ∘ select (passiveSigma σ q) τ)) :
    NearIn α (ρ ∘ s) pw (frozenSlice free α) order A (fun _ => fW ∘ JW.input)
      (fun _ => fU ∘ JU.input ∘ select σ τ) := by
  let P := select (passiveSigma σ q) τ
  let v (i : ℕ) := Stage.graphState (B.point (s i))
  have ev : (fun i => realOrdinaryGraphInput (α i) (v i)) = B.point ∘ s := by
    funext i
    rw [erased]
    exact Stage.graphInput_erase _
  have point (i : ℕ) : realOrdinaryGraphInput (α i) (v i) = B.point (s i) := congrFun ev i
  have es : (frozenSlice free fun i => realOrdinaryGraphInput (α i) (v i)) =
      frozenSlice free B.point ∘ s := by rw [ev]; rfl
  have conv : Tendsto v atTop (𝓝 u) := (graphState_tendsto B.ordinary_converges).comp hs
  have nonneg := unit.mono (fun _ hi => hi.1.le)
  have both := roomW.inter roomU nonneg
  have op : IsOpen ((YW 0).core.realDomain ∩ (P ⁻¹' (YU 0).core.realDomain)) :=
    (YW 0).core.realDomain_open.inter ((YU 0).core.realDomain_open.preimage P.continuous)
  have near (j : Fin q) : NearIn B.point ρ pw (frozenSlice free B.point) (order + 1) A
      (fun _ z => solveFields YW idxW readyW regW z j)
      (fun _ z => solveFields YU idx readyU regU (P z) j) :=
    NearIn.of_room (fields (order + 1) A (by omega) j).1 both op
      (fun _ _ hz => (solveFields_eq hz.1 j).symm)
      (fun _ _ hz => (solveFields_eq hz.2 j).symm) nonneg
  have grow (j : Fin q) : GrowIn B.point ρ pw (frozenSlice free B.point) (order + 2) 0
      (fun _ z => solveFields YU idx readyU regU (P z) j) := by
    obtain ⟨c, hc, dom⟩ := roomU
    refine GrowIn.of_eventuallyEq (fields (order + 2) A reserve j).2 ⟨c, hc, ?_⟩ nonneg
    filter_upwards [dom] with i hi x hx
    filter_upwards [((YU 0).core.realDomain_open.preimage P.continuous).mem_nhds (hi hx)] with z hz
    exact (solveFields_eq hz j).symm
  have zeros := zero_of_slots (readyU := readyU) (regU := regU) (passiveSigma σ q) τ roomU
    (frozenSlice_anchor free _) unit zero
  have srcW := solvedW.mono (fun _ hy => JW.source_of_scalar hy)
  have srcU : RoomIn α (ρ ∘ s) pw (frozenSlice free α) (select σ τ ⁻¹' JU.1.problem.sourceDomain) :=
    solvedU.mono fun _ hy => JU.source_of_scalar hy
  have package := solve_slot_near JW JU σ τ free (α := α) (v := v)
    (order := order) (fW := fW) (fU := fU ∘ P) hA
    (lim.comp hs) (hs.eventually unit) (by rwa [JW.1.root_eq]) (by rwa [JU.1.root_eq])
    (by
      filter_upwards [hs.eventually zeros] with i hi
      rw [point]
      exact hi) srcW srcU
    (fun j => by rw [es, ev]; exact (near j).reindex hs)
    (fun j => by rw [es, ev]; exact (grow j).reindex hs)
    (by rw [es, ev]; exact read.reindex hs)
    (by rw [es, ev]; exact control.reindex hs)
  have eq : (fun y => (fU ∘ P) (realOrdinaryGraphInput y (JU.2.1.value (select σ τ y)))) =
      fU ∘ JU.input ∘ select σ τ := by
    funext y
    simp only [Function.comp_apply, P, select_graphInput, Stage.Solution.input]
  rw [eq] at package
  exact package

#print axioms paired_read_near

end Hilbert16.CleanRoom
