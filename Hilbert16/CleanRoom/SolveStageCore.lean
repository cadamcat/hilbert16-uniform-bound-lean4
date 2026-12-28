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
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.SolveGraphs
import Hilbert16.CleanRoom.SolveMonomials
import Hilbert16.CleanRoom.SolveSlotsReplay
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrackedRegime
/-! # The slot comparisons of a replay across a solve, in stage form

The slot comparisons of a replay through a budget, on the frozen balls
about lifted anchors that are the solved anchors with their solved blocks
reinserted, pass across a solve: the solved stages satisfy the slot
comparisons through a smaller budget about the solved lifted anchors. The
remaining clauses of the comparison after the solve, namely the tracking of
the solved center anchors and the two solved rooms, are inputs here.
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

/-- The solved center equations vanish at the selected anchors when the
slots they read do, and the anchors are selected into the center room. -/
theorem zero_of_slots {N' K' : ℕ} (σ' : Fin (NU + q) → Fin N') (τF : Fin KU → Fin K')
    {a : ℕ → Space (N' + K')} {ρ : ℕ → ℝ} {power : ℕ} {slice : ℕ → Set (Space (N' + K'))}
    (room : RoomIn a ρ power slice (select σ' τF ⁻¹' (YU 0).core.realDomain))
    (anchor : ∀ i, a i ∈ slice i) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (graph : ∀ᶠ i in atTop, ∀ l, (YU (idx l)).value (select σ' τF (a i)) = 0) :
    ∀ᶠ i in atTop, solveFields YU idx readyU regU (select σ' τF (a i)) = 0 := by
  obtain ⟨c, hc, ev⟩ := room
  filter_upwards [ev, unit, graph] with i hi hu hg
  have mem : a i ∈ region a ρ power slice c i :=
    ⟨mem_ball_self (mul_pos hc (pow_pos hu.1 power)), anchor i⟩
  funext l
  simp only [solveFields_eq (hi mem) l, hg l, Pi.zero_apply]

/-- Read the two tuples at a fixed assignment. Keep the assigned
index for later equations as well as for the present solve. -/
def SlotSamples {n k n' k' d d' c : ℕ} (σ : Fin n → Fin n') (τ : Fin k → Fin k')
    (ι : Fin d → Fin d') (x : ℕ → Space (n' + k')) (free : Fin c → Fin k')
    (ρ : ℕ → ℝ) (power budget : ℕ)
    (f : Fin d → Space (n + k) → ℝ) (g : Fin d' → Space (n' + k') → ℝ) : Prop :=
  ∀ o a, o + a ≤ budget → ∀ i,
    NearIn x ρ power (frozenSlice free x) o a (fun _ => g (ι i)) (fun _ => f i ∘ select σ τ) ∧
    GrowIn x ρ power (frozenSlice free x) o 0 (fun _ => f i ∘ select σ τ)

/-- The slot comparisons of a replay pass across a solve, given the tracking
of the solved center anchors and the two solved rooms. -/
theorem slotsTrack_solve_core (JW : Stage.Solution YW idxW readyW regW)
    (JU : Stage.Solution YU idx readyU regU) (σ : Fin NU → Fin NW) (τF : Fin KU → Fin KW)
    (τB : Fin (dU + 1) → Fin (dW + 1)) (hidx : ∀ l, idxW l = τB (idx l))
    {r : ℕ} (τM : Fin r → Fin (dW + 1)) (γs : Fin r → Space MU)
    {k₁ : ℕ} (freeW : Fin k₁ → Fin KW)
    (BU' : PacketRegimeWitness (JU.scalar 0).core) (BW' : PacketRegimeWitness (JW.scalar 0).core)
    {v : ℕ → Space q} {ρ : ℕ → ℝ} {s' : ℕ → ℕ} {power budget budget' : ℕ}
    (hbudget : budget' + power + 2 ≤ budget)
    (lim : Tendsto ρ atTop (𝓝 0)) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (hvW : Tendsto v atTop (𝓝 JW.1.problem.root))
    (hvU : Tendsto v atTop (𝓝 JU.1.problem.root))
    (graph : ∀ᶠ i in atTop, ∀ l, (YU (idx l)).value
      (select (passiveSigma σ q) τF (realOrdinaryGraphInput (BW'.point i) (v i))) = 0)
    (roomW : RoomIn (fun i => realOrdinaryGraphInput (BW'.point i) (v i)) ρ power
      (frozenSlice freeW fun i => realOrdinaryGraphInput (BW'.point i) (v i))
      (YW 0).core.realDomain)
    (roomU : RoomIn (fun i => realOrdinaryGraphInput (BW'.point i) (v i)) ρ power
      (frozenSlice freeW fun i => realOrdinaryGraphInput (BW'.point i) (v i))
      (select (passiveSigma σ q) τF ⁻¹' (YU 0).core.realDomain))
    (slots : ∀ o A, o + A ≤ budget → ∀ l,
      NearIn (fun i => realOrdinaryGraphInput (BW'.point i) (v i)) ρ power
        (frozenSlice freeW fun i => realOrdinaryGraphInput (BW'.point i) (v i)) o A
        (fun _ => (YW (τB l)).value) (fun _ => (YU l).value ∘ select (passiveSigma σ q) τF) ∧
      GrowIn (fun i => realOrdinaryGraphInput (BW'.point i) (v i)) ρ power
        (frozenSlice freeW fun i => realOrdinaryGraphInput (BW'.point i) (v i)) o 0
        (fun _ => (YU l).value ∘ select (passiveSigma σ q) τF))
    (monomials : ∀ o A, o + A ≤ budget → ∀ t,
      NearIn (fun i => realOrdinaryGraphInput (BW'.point i) (v i)) ρ power
        (frozenSlice freeW fun i => realOrdinaryGraphInput (BW'.point i) (v i)) o A
        (fun _ => (YW (τM t)).value)
        (fun _ => monomialValue (YU 0) (γs t) ∘ select (passiveSigma σ q) τF) ∧
      GrowIn (fun i => realOrdinaryGraphInput (BW'.point i) (v i)) ρ power
        (frozenSlice freeW fun i => realOrdinaryGraphInput (BW'.point i) (v i)) o 0
        (fun _ => monomialValue (YU 0) (γs t) ∘ select (passiveSigma σ q) τF))
    (track : Tracks BU'.point bU (fun i => select σ τF (BW'.point i)) s')
    (roomW' : RoomIn BW'.point ρ power (frozenSlice freeW BW'.point)
      (JW.scalar 0).core.realDomain)
    (roomU' : RoomIn BW'.point ρ power (frozenSlice freeW BW'.point)
      (select σ τF ⁻¹' (JU.scalar 0).core.realDomain)) :
    SlotsTrack JU.scalar BU' JW.scalar BW' σ τF freeW ρ s' power budget' γs ∧
    SlotSamples σ τF τB BW'.point freeW ρ power budget'
      (fun i => (JU.scalar i).value) (fun i => (JW.scalar i).value) := by
  have zero := zero_of_slots (readyU := readyU) (regU := regU) (passiveSigma σ q) τF roomU
    (frozenSlice_anchor freeW _) unit graph
  have readings := solve_slots_replay JW JU σ τF τB hidx freeW hbudget lim unit hvW hvU zero
    roomW roomU slots roomW' roomU'
  exact ⟨⟨τB, τM, track, roomW', roomU', readings,
    solve_monomials_replay JW JU σ τF τB hidx τM γs freeW hbudget lim unit hvW hvU zero roomW
      roomU slots monomials roomW' roomU'⟩, readings⟩

#print axioms zero_of_slots
#print axioms slotsTrack_solve_core

end Hilbert16.CleanRoom
