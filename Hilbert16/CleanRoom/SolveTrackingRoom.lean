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
import Hilbert16.CleanRoom.LimitsAlong
import Hilbert16.CleanRoom.RegionRoom
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.SolveAnchor
import Hilbert16.CleanRoom.SolveRoom
import Hilbert16.CleanRoom.SolveStage
import Hilbert16.CleanRoom.SolveTrack
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
/-! # Tracking points and domains after solving a block

The selection keeps the solved block. Erasing it therefore commutes with
selection. To test the selected domain at an erased point, reinsert the
unknown of the lifted anchor. The selected point lies in the old domain
and stays close to a point tracking the old center anchors, so its erasure
lies in the solved domain.
Source: `04-calculus.tex:998–1105`, `05-elimination.tex:319–332,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {n n' k k' q : ℕ} {σ : Fin n → Fin n'} {τ : Fin k → Fin k'}

/-- Erasing a block fixed by the selection commutes with selection. -/
theorem select_eraseGraphState (σ : Fin n → Fin n') (τ : Fin k → Fin k')
    (x : Space ((n' + q) + k')) :
    select σ τ (eraseGraphState x) = eraseGraphState (select (passiveSigma σ q) τ x) := by
  funext l
  refine Fin.addCases (fun j => ?_) (fun i => ?_) l <;>
    simp only [eraseGraphState, Fin.append_left, Fin.append_right, select_ordinary, select_free,
      passiveSigma, Fin.addCases_left]

variable {A : ℕ → Space ((n + q) + k)} {a : ℕ → Space ((n' + q) + k')}
  {b : Space n} {u : Space q} {s : ℕ → ℕ} {a' : ℕ → Space (n' + k')}

/-- The selected erased anchors track the solved center anchors when
the index of the center anchor factors through the center subsequence. -/
theorem Tracks.erase_select
    (h : Tracks A (Fin.append b u) (fun i => select (passiveSigma σ q) τ (a i)) s)
    {A' : ℕ → Space (n + k)} {sc sw s' : ℕ → ℕ} (hsw : Tendsto sw atTop atTop)
    (hs' : Tendsto s' atTop atTop) (factor : ∀ᶠ i in atTop, s (sw i) = sc (s' i))
    (hA' : A' = fun i => eraseGraphState (A (sc i)))
    (ha' : a' = fun i => eraseGraphState (a (sw i))) :
    Tracks A' b (fun i => select σ τ (a' i)) s' := by
  rw [hA', ha']
  simp only [select_eraseGraphState]
  exact h.erase sc sw hsw hs' factor

/-- The selected cut balls lie in the solved center domain. The center
anchors need only be tracked by the selected lifted anchors. -/
theorem RoomIn.solve_select {T : Type} {m d : ℕ} {F : FlagSignature m k}
    {Y : Fin (d + 1) → RealPacketField T F (n + q) (Fin.append b u)}
    {idx : Fin q → Fin (d + 1)} {ready : Stage.SolverReady Y} {reg : Stage.Regular Y idx}
    (J : Stage.Solution Y idx ready reg) (B : PacketRegimeWitness (Y 0).core)
    (track : Tracks B.point (Fin.append b u) (fun i => select (passiveSigma σ q) τ (a i)) s)
    {sw : ℕ → ℕ} (hsw : Tendsto sw atTop atTop)
    (ha' : a' = fun i => eraseGraphState (a (sw i)))
    {k₀ : ℕ} {free : Fin k₀ → Fin k'} {ρ : ℕ → ℝ} {power : ℕ}
    (room : RoomIn a ρ power (frozenSlice free a)
      (select (passiveSigma σ q) τ ⁻¹' (Y 0).core.realDomain))
    (unit : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1) :
    RoomIn a' (ρ ∘ sw) power (frozenSlice free a') (select σ τ ⁻¹' (J.scalar 0).core.realDomain) := by
  let g (i : ℕ) (y : Space (n' + k')) : Space ((n' + q) + k') :=
    realOrdinaryGraphInput y (Stage.graphState (a (sw i)))
  have step (i : ℕ) (y : Space (n' + k')) : dist (g i y) (a (sw i)) ≤ dist y (a' i) := by
    rw [ha']
    have h := dist_graphInput_le (n := n') (k := k') (q := q) y (eraseGraphState (a (sw i)))
      (Stage.graphState (a (sw i)))
    rw [Stage.graphInput_erase] at h
    exact h
  refine RoomIn.of_map sw hsw room g one_pos
    (Eventually.of_forall fun i y _ => (step i y).trans (one_mul _).symm.le)
    (Eventually.of_forall (frozen_implicit_into free a sw a' ha')) ?_ unit
  obtain ⟨r, hr, box⟩ := J.room_near B 2
  refine ⟨min (r / 2) 1, lt_min (half_pos hr) one_pos, ?_⟩
  filter_upwards [hsw.eventually (track.1.eventually box), hsw.eventually (track.near hr)]
    with i hb hn y _ hd hy
  have near := lt_of_le_of_lt ((dist_select_le (σ := passiveSigma σ q) (τF := τ)
    (g i y) (a (sw i))).trans (step i y)) hd
  obtain ⟨ord, fr⟩ := hn _ (lt_of_lt_of_le near (min_le_left _ _))
  have hd1 := lt_of_lt_of_le near (min_le_right (r / 2) 1)
  have mem := hb _ hy ord (fun j => (fr j).trans (by linarith))
  change eraseGraphState (select (passiveSigma σ q) τ (g i y)) ∈ (J.scalar 0).core.realDomain at mem
  rw [← select_eraseGraphState, show eraseGraphState (g i y) = y from
    erase_graphInput (n := n') (k := k') y _] at mem
  exact mem

#print axioms select_eraseGraphState
#print axioms Tracks.erase_select
#print axioms RoomIn.solve_select

end Hilbert16.CleanRoom
