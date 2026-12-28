import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.SolveFieldsNear
import Hilbert16.CleanRoom.SolveGraphs
import Hilbert16.CleanRoom.SolveScalarNear
import Hilbert16.CleanRoom.SolvedPrefix
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # The slot comparisons of a replay across a solve

The slot comparisons of a replay before a solve, through a budget of orders
and accuracies, give the slot comparisons of the solved stages through a
smaller budget, on the frozen balls about the erased anchors inside both
solved rooms. The inputs are: the lifted solve reads the slots assigned to
the center ones; the center equations vanish at the selected anchors; and
the anchors' solved blocks converge to the roots of both solves. The budget
drops by the power of the balls and two orders: one for the comparison of
the roots and one for the growth of the center fields along the segments.
Source: `04-calculus.tex:943–953`, `05-elimination.tex:319–332,528–556`. -/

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
  {uW : Space q} {YW : Fin (dW + 1) → RealPacketField TW GW (NW + q) (Fin.append bW uW)}
  {idxW : Fin q → Fin (dW + 1)} {readyW : Stage.SolverReady YW} {regW : Stage.Regular YW idxW}

/-- The slot comparisons of a replay pass across a solve. -/
theorem solve_slots_replay (JW : Stage.Solution YW idxW readyW regW)
    (JU : Stage.Solution YU idx readyU regU) (σ : Fin NU → Fin NW) (τF : Fin KU → Fin KW)
    (τB : Fin (dU + 1) → Fin (dW + 1)) (hidx : ∀ l, idxW l = τB (idx l))
    {k₁ : ℕ} (freeW : Fin k₁ → Fin KW) {α : ℕ → Space (NW + KW)} {v : ℕ → Space q}
    {ρ : ℕ → ℝ} {power budget budget' : ℕ} (hbudget : budget' + power + 2 ≤ budget)
    (lim : Tendsto ρ atTop (𝓝 0)) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (hvW : Tendsto v atTop (𝓝 JW.1.problem.root))
    (hvU : Tendsto v atTop (𝓝 JU.1.problem.root))
    (zero : ∀ᶠ i in atTop, solveFields YU idx readyU regU
      (select (passiveSigma σ q) τF (realOrdinaryGraphInput (α i) (v i))) = 0)
    (roomW : RoomIn (fun i => realOrdinaryGraphInput (α i) (v i)) ρ power
      (frozenSlice freeW fun i => realOrdinaryGraphInput (α i) (v i)) (YW 0).core.realDomain)
    (roomU : RoomIn (fun i => realOrdinaryGraphInput (α i) (v i)) ρ power
      (frozenSlice freeW fun i => realOrdinaryGraphInput (α i) (v i))
      (select (passiveSigma σ q) τF ⁻¹' (YU 0).core.realDomain))
    (slots : ∀ o A, o + A ≤ budget → ∀ l,
      NearIn (fun i => realOrdinaryGraphInput (α i) (v i)) ρ power
        (frozenSlice freeW fun i => realOrdinaryGraphInput (α i) (v i)) o A
        (fun _ => (YW (τB l)).value) (fun _ => (YU l).value ∘ select (passiveSigma σ q) τF) ∧
      GrowIn (fun i => realOrdinaryGraphInput (α i) (v i)) ρ power
        (frozenSlice freeW fun i => realOrdinaryGraphInput (α i) (v i)) o 0
        (fun _ => (YU l).value ∘ select (passiveSigma σ q) τF))
    (roomW' : RoomIn α ρ power (frozenSlice freeW α) (JW.scalar 0).core.realDomain)
    (roomU' : RoomIn α ρ power (frozenSlice freeW α)
      (select σ τF ⁻¹' (JU.scalar 0).core.realDomain)) :
    ∀ o A, o + A ≤ budget' → ∀ i,
      NearIn α ρ power (frozenSlice freeW α) o A (fun _ => (JW.scalar (τB i)).value)
        (fun _ => (JU.scalar i).value ∘ select σ τF) ∧
      GrowIn α ρ power (frozenSlice freeW α) o 0 (fun _ => (JU.scalar i).value ∘ select σ τF) := by
  have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
  -- the source rooms of both solves
  have srcW : RoomIn α ρ power (frozenSlice freeW α) JW.1.problem.sourceDomain := by
    obtain ⟨c, hc, ev⟩ := roomW'
    exact ⟨c, hc, ev.mono fun i hi y hy => JW.source_of_scalar (hi hy)⟩
  have srcU : RoomIn α ρ power (frozenSlice freeW α)
      (select σ τF ⁻¹' JU.1.problem.sourceDomain) := by
    obtain ⟨c, hc, ev⟩ := roomU'
    exact ⟨c, hc, ev.mono fun i hi y hy => JU.source_of_scalar (hi hy)⟩
  intro o A hoA i
  -- the accuracy used: at least one above the power
  obtain ⟨A₁, hA₁⟩ : ∃ x, max A (power + 1) = x := ⟨_, rfl⟩
  have hAA : A ≤ A₁ := by rw [← hA₁]; exact le_max_left _ _
  have hpA : power < A₁ := by rw [← hA₁]; exact lt_of_lt_of_le (Nat.lt_succ_self power) (le_max_right _ _)
  have hA₁b : o + 1 + A₁ ≤ budget := by
    rw [← hA₁]
    rcases le_total A (power + 1) with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  -- the solved fields from the slots
  have fieldsNear := (solveFields_of_slots (readyW := readyW) (regW := regW) (readyU := readyU)
    (regU := regU) (passiveSigma σ q) τF τB hidx roomW roomU
    (fun l => (slots (o + 1) A₁ hA₁b l).1) (fun l => (slots (o + 1) A₁ hA₁b l).2) nonneg).1
  have fieldsGrow := (solveFields_of_slots (readyW := readyW) (regW := regW) (readyU := readyU)
    (regU := regU) (passiveSigma σ q) τF τB hidx roomW roomU
    (fun l => (slots (o + 1 + 1) 0 (by omega) l).1)
    (fun l => (slots (o + 1 + 1) 0 (by omega) l).2) nonneg).2
  refine ⟨?_, ?_⟩
  · have hJ := (slots o A₁ (by omega) i).1
    have gJ := (slots (o + 2) 0 (by omega) i).2
    have nearS := solve_scalar_near JW JU σ τF freeW hpA lim unit hvW hvU zero srcW srcU
      fieldsNear fieldsGrow τB i hJ gJ roomW' roomU'
    exact NearIn.of_le nearS le_rfl hAA unit
  · have gJ := (slots o 0 (by omega) i).2
    exact solve_scalar_grow JW JU σ τF freeW (Nat.le_add_left 1 o) hpA lim unit hvW hvU zero srcW
      srcU fieldsNear fieldsGrow (Nat.le_succ o) i gJ roomU'

#print axioms solve_slots_replay

end Hilbert16.CleanRoom
