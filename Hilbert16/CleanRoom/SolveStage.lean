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
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionTools
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.SolveAnchor
import Hilbert16.CleanRoom.SolveStageCore
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrackedRegime
/-! # The slot comparisons of a replay across a solve, about the anchors

The slot comparisons of a replay about the lifted anchors, read along a
subsequence whose erased points are the solved lifted anchors, pass across
the solve. The solved blocks of the lifted anchors converge to the roots of
both solves: to the lifted root through the ordinary limit of the lifted
anchors, and to the center root through the tracking of the selected
lifted anchors, since the selection keeps the solved block.
Source: `04-calculus.tex:943–953`, `05-elimination.tex:319–332,528–556`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The selection keeps the solved block. -/
theorem graphState_select {n n' k k' q : ℕ} (σ : Fin n → Fin n') (τ : Fin k → Fin k')
    (x : Space ((n' + q) + k')) :
    Stage.graphState (select (passiveSigma σ q) τ x) = Stage.graphState x := by
  funext j
  simp only [Stage.graphState, select_ordinary, passiveSigma, Fin.addCases_right]

/-- The solved blocks of points whose ordinary parts converge converge to the
solved part of the limit. -/
theorem graphState_tendsto {n q k : ℕ} {x : ℕ → Space ((n + q) + k)} {b : Space n}
    {u : Space q}
    (h : Tendsto (fun i => fun j : Fin (n + q) => x i (Fin.castAdd k j)) atTop
      (𝓝 (Fin.append b u))) :
    Tendsto (fun i => Stage.graphState (x i)) atTop (𝓝 u) := by
  refine tendsto_pi_nhds.2 fun j => ?_
  have := ((continuous_apply (Fin.natAdd n j)).tendsto _).comp h
  simpa only [Function.comp_def, Fin.append_right, Stage.graphState] using this

variable {TU : Type} {MU NU KU dU q : ℕ} {GU : FlagSignature MU KU} {bU : Space NU}
  {u : Space q} {YU : Fin (dU + 1) → RealPacketField TU GU (NU + q) (Fin.append bU u)}
  {idx : Fin q → Fin (dU + 1)} {readyU : Stage.SolverReady YU} {regU : Stage.Regular YU idx}
  {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {bW : Space NW}
  {uW : Space q} {YW : Fin (dW + 1) → RealPacketField TW GW (NW + q) (Fin.append bW uW)}
  {idxW : Fin q → Fin (dW + 1)} {readyW : Stage.SolverReady YW} {regW : Stage.Regular YW idxW}

/-- The solved blocks of the lifted anchors converge to the roots of both
solves. -/
theorem solved_blocks_roots (JW : Stage.Solution YW idxW readyW regW)
    (JU : Stage.Solution YU idx readyU regU) (BW : PacketRegimeWitness (YW 0).core)
    (σ : Fin NU → Fin NW) (τF : Fin KU → Fin KW) {AU : ℕ → Space ((NU + q) + KU)}
    {s : ℕ → ℕ}
    (track : Tracks AU (Fin.append bU u) (fun i => select (passiveSigma σ q) τF (BW.point i)) s)
    {t : ℕ → ℕ} (ht : Tendsto t atTop atTop) :
    Tendsto (fun a => Stage.graphState (BW.point (t a))) atTop (𝓝 JW.1.problem.root) ∧
      Tendsto (fun a => Stage.graphState (BW.point (t a))) atTop (𝓝 JU.1.problem.root) := by
  rw [JW.1.root_eq, JU.1.root_eq]
  refine ⟨(graphState_tendsto BW.ordinary_converges).comp ht, ?_⟩
  have h := graphState_tendsto track.2.1
  simp only [graphState_select] at h
  exact h.comp ht

/-- The slot comparisons of a replay about the lifted anchors pass across a
solve, along a subsequence whose erased lifted anchors are the solved
lifted anchors; the tracking of the solved center anchors and the two
solved rooms are inputs. -/
theorem slotsTrack_solve (JW : Stage.Solution YW idxW readyW regW)
    (JU : Stage.Solution YU idx readyU regU) (σ : Fin NU → Fin NW) (τF : Fin KU → Fin KW)
    (τB : Fin (dU + 1) → Fin (dW + 1)) (hidx : ∀ l, idxW l = τB (idx l))
    {r : ℕ} (τM : Fin r → Fin (dW + 1)) (γs : Fin r → Space MU)
    {k₁ : ℕ} (freeW : Fin k₁ → Fin KW) (BW : PacketRegimeWitness (YW 0).core)
    {AU : ℕ → Space ((NU + q) + KU)} {s : ℕ → ℕ}
    (track₀ : Tracks AU (Fin.append bU u) (fun i => select (passiveSigma σ q) τF (BW.point i)) s)
    (BU' : PacketRegimeWitness (JU.scalar 0).core) (BW' : PacketRegimeWitness (JW.scalar 0).core)
    {t : ℕ → ℕ} (ht : Tendsto t atTop atTop)
    (hBW' : ∀ a, BW'.point a = eraseGraphState (BW.point (t a)))
    {ρ : ℕ → ℝ} {s' : ℕ → ℕ} {power budget budget' : ℕ}
    (hbudget : budget' + power + 2 ≤ budget)
    (lim : Tendsto ρ atTop (𝓝 0)) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (graph : ∀ᶠ i in atTop, ∀ l,
      (YU (idx l)).value (select (passiveSigma σ q) τF (BW.point i)) = 0)
    (roomW : RoomIn BW.point ρ power (frozenSlice freeW BW.point) (YW 0).core.realDomain)
    (roomU : RoomIn BW.point ρ power (frozenSlice freeW BW.point)
      (select (passiveSigma σ q) τF ⁻¹' (YU 0).core.realDomain))
    (leavesB : ∀ o A, o + A ≤ budget → ∀ l,
      NearIn BW.point ρ power (frozenSlice freeW BW.point) o A (fun _ => (YW (τB l)).value)
        (fun _ => (YU l).value ∘ select (passiveSigma σ q) τF) ∧
      GrowIn BW.point ρ power (frozenSlice freeW BW.point) o 0
        (fun _ => (YU l).value ∘ select (passiveSigma σ q) τF))
    (leavesM : ∀ o A, o + A ≤ budget → ∀ t,
      NearIn BW.point ρ power (frozenSlice freeW BW.point) o A (fun _ => (YW (τM t)).value)
        (fun _ => monomialValue (YU 0) (γs t) ∘ select (passiveSigma σ q) τF) ∧
      GrowIn BW.point ρ power (frozenSlice freeW BW.point) o 0
        (fun _ => monomialValue (YU 0) (γs t) ∘ select (passiveSigma σ q) τF))
    (track : Tracks BU'.point bU (fun i => select σ τF (BW'.point i)) s')
    (roomW' : RoomIn BW'.point (ρ ∘ t) power (frozenSlice freeW BW'.point)
      (JW.scalar 0).core.realDomain)
    (roomU' : RoomIn BW'.point (ρ ∘ t) power (frozenSlice freeW BW'.point)
      (select σ τF ⁻¹' (JU.scalar 0).core.realDomain)) :
    SlotsTrack JU.scalar BU' JW.scalar BW' σ τF freeW (ρ ∘ t) s' power budget' γs ∧
    SlotSamples σ τF τB BW'.point freeW (ρ ∘ t) power budget'
      (fun i => (JU.scalar i).value) (fun i => (JW.scalar i).value) := by
  obtain ⟨hvW, hvU⟩ := solved_blocks_roots JW JU BW σ τF track₀ ht
  obtain ⟨v, hv⟩ : ∃ v : ℕ → Space q, (fun i => Stage.graphState (BW.point (t i))) = v :=
    ⟨_, rfl⟩
  rw [hv] at hvW hvU
  have e : (fun i => realOrdinaryGraphInput (BW'.point i) (v i)) = BW.point ∘ t :=
    funext fun i => by
      rw [← hv, hBW' i]
      exact Stage.graphInput_erase _
  have es : (frozenSlice freeW fun i => realOrdinaryGraphInput (BW'.point i) (v i)) =
      frozenSlice freeW BW.point ∘ t := by
    rw [e]
    rfl
  refine slotsTrack_solve_core JW JU σ τF τB hidx τM γs freeW BU' BW' hbudget (lim.comp ht)
    (ht.eventually unit) hvW hvU ?_ ?_ ?_ ?_ ?_ track roomW' roomU'
  · filter_upwards [ht.eventually graph] with a ha l
    rw [show realOrdinaryGraphInput (BW'.point a) (v a) = BW.point (t a) from congrFun e a]
    exact ha l
  · rw [es, e]
    exact RoomIn.reindex roomW ht
  · rw [es, e]
    exact RoomIn.reindex roomU ht
  · intro o A h l
    rw [es, e]
    exact ⟨(leavesB o A h l).1.reindex ht, (leavesB o A h l).2.reindex ht⟩
  · intro o A h l
    rw [es, e]
    exact ⟨(leavesM o A h l).1.reindex ht, (leavesM o A h l).2.reindex ht⟩

#print axioms graphState_select
#print axioms graphState_tendsto
#print axioms solved_blocks_roots
#print axioms slotsTrack_solve

end Hilbert16.CleanRoom
