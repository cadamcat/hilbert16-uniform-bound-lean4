import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Equation
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.EquationAppend
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Field
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SelectedRootLimit
import Hilbert16.CleanRoom.SolvedPrefix
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.TrackingChange
/-! # Tracking back through a solved graph

At the limiting unknown the selected equations have residual tending to
zero. This holds at every tracking sequence in the solved chart, including
the images of later corrected anchors. The branch estimate then gives
convergence of the unknown and tracking of the full graph input.
Source: `04-calculus.tex:197–220,675–687,943–953`, `05-elimination.tex:319–332,387–400`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Reinsert a converging unknown into points tracking erased anchors. -/
theorem Tracks.insert {n q k : ℕ} {a : ℕ → Space ((n + q) + k)} {b : Space n}
    {y : ℕ → Space (n + k)} {s t : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (h : Tracks (fun i => eraseGraphState (a (s i))) b y t)
    {v : ℕ → Space q} {u : Space q} (hv : Tendsto v atTop (𝓝 u)) :
    Tracks a (Fin.append b u) (fun i => realOrdinaryGraphInput (y i) (v i)) (s ∘ t) := by
  refine ⟨hs.comp h.1, tendsto_pi_nhds.mpr fun j => ?_, fun ε hε => ?_⟩
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simpa only [realOrdinaryGraphInput, packetOrdinaryInput, Fin.append_left] using
        tendsto_pi_nhds.mp h.2.1 l
    · simpa only [realOrdinaryGraphInput, Fin.append_left, Fin.append_right] using
        tendsto_pi_nhds.mp hv l
  · filter_upwards [h.2.2 ε hε] with i hi j
    simpa only [Function.comp_apply, realOrdinaryGraphInput, packetFreeInput, eraseGraphState,
      Fin.append_right] using hi j

variable {T Tag : Type} {m k n M K l q d : ℕ} {F : FlagSignature m k} {b : Space n}
  {G : FlagSignature M K} {c : Space l} {u : Space q}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag G (l + q) (Fin.append c u)}
  {B : PacketRegimeWitness (Y 0).core}

/-- The input of a solved chart tracks the anchors before the solve. -/
theorem StageHistory.tracks_solved_input (H : StageHistory source Y B)
    {idx : Fin q → Fin (d + 1)} {reg : Stage.Regular Y idx} (J : Stage.Solution Y idx H.ready reg)
    {s t : ℕ → ℕ} (hs : Tendsto s atTop atTop) {y : ℕ → Space (l + K)}
    (h : Tracks (fun i => eraseGraphState (B.point (s i))) c y t)
    (inside : ∀ᶠ i in atTop, y i ∈ (J.scalar 0).core.realDomain) :
    Tracks B.point (Fin.append c u) (J.input ∘ y) (s ∘ t) := by
  have dom := inside.mono fun _ hy => J.source_of_scalar hy
  let x (i : ℕ) := realOrdinaryGraphInput (y i) u
  have test : Tracks B.point (Fin.append c u) x (s ∘ t) :=
    Tracks.insert hs h tendsto_const_nhds
  have room : ∀ᶠ i in atTop, x i ∈ (Y 0).core.realDomain := dom.mono fun i hi =>
    J.1.context_room (y i) hi u (mem_closedBall_self J.1.problem.radius_positive.le)
  have residual : Tendsto (fun i => J.1.problem.equation (Fin.append (y i) u)) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    have cut := (H.packet_result (.base (idx j))
      (show H.packet (.base (idx j)) = some (Y (idx j)) from rfl)).1
    have conv := H.tendsto_value_tracking (.base (idx j)) rfl (H.positive (idx j)) cut test room
      ((H.selected_equation_tendsto_zero idx reg B j).comp test.1)
    refine conv.congr' ?_
    filter_upwards [room] with i hi
    rw [J.1.actual_equation, RealSquarePacketSystem.equation_append,
      Stage.equation_value Y idx H.ready reg j _ hi]
    rfl
  have hv : Tendsto (fun i => J.2.1.value (y i)) atTop (𝓝 u) := by
    have zero := (J.1.problem.linearization.symm.continuous.tendsto 0).comp residual
    rw [map_zero] at zero
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ?_ (by simpa only [norm_zero, mul_zero] using zero.norm.const_mul (2 : ℝ))
    filter_upwards [dom] with i hi
    have correction := J.2.1.correction (y i) hi
    rw [J.1.root_eq] at correction
    exact correction
  exact Tracks.insert hs h hv

#print axioms Tracks.insert
#print axioms StageHistory.tracks_solved_input

end Hilbert16.CleanRoom
