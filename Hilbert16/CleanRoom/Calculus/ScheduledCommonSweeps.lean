import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchLimit
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.PreparedSweepsOnFittedBox
import Hilbert16.CleanRoom.Calculus.PreparedSweepsOnSelectedSlot
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomTrials
import Hilbert16.CleanRoom.Calculus.ScheduledCommonFar
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedColumnCurves
import Hilbert16.CleanRoom.Calculus.WideBranchJets
import Hilbert16.CleanRoom.Calculus.WideReads
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
/-! # One neighborhood for the real sweeps of the solved chart

First keep the whole real graph in the square's reading room. The
ordinary curves and the free path then control the branch at each
new order, over that same room and with new numerical thresholds.
Source: `04-calculus.tex:46–77,540–605,663–694,795–869,1077–1087`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination JointGrowth
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {X : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}

theorem SheetGraph.commonCurveJets (G : SheetGraph X L weight) (read : X.square.CommonRegionReads) :
    ∃ U, IsOpen U ∧ b ∈ U ∧ ∀ d, G.CurveJetsOn U d := by
  obtain ⟨N, opened, centre, every⟩ := read
  obtain ⟨δ, pos, fit⟩ := Metric.isOpen_iff.mp opened _ centre
  have continuous : ContinuousAt L.realInput b := L.real_analytic.continuousAt
  obtain ⟨ε, ε0, control⟩ := Metric.continuousAt_iff.mp continuous (δ / 2) (half_pos pos)
  obtain ⟨κ, κ0, close⟩ := X.branch_near_limit G.room G.wide L
  obtain ⟨T, T0, bound⟩ := close (δ / 2) (half_pos pos)
  let U := G.box ∩ ball b (min ε κ)
  have openU : IsOpen U := G.box_open.inter isOpen_ball
  let level := max G.level T
  have above : G.level ≤ level := le_max_left _ _
  have sub : productSet U (farFree F level) ⊆ G.room.problem.sourceDomain :=
    fun y hy => G.wide_source ⟨hy.1.1, farFree_mono F G.level_nonneg above hy.2⟩
  have near (y) (hy : y ∈ productSet U (farFree F level)) :
      Fin.append (fun j => y (Fin.castAdd k j)) (G.wide.value y) ∈ N := by
    let x := packetOrdinaryInput y
    let p := packetFreeInput y
    have split : Fin.append x p = y := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [x, packetOrdinaryInput, Fin.append_left]
      · simp only [p, packetFreeInput, Fin.append_right]
    have before : dist x b < min ε κ := hy.1.2
    have inside : ‖x - b‖ < κ := by rw [← dist_eq_norm]; exact before.trans_le (min_le_right _ _)
    have small := (bound x inside p (farFree_mono F T0 (le_max_right _ _) hy.2)
      (by rw [split]; exact sub hy)).2
    rw [split] at small
    have base := control (before.trans_le (min_le_left _ _))
    rw [L.real_base] at base
    apply fit
    rw [mem_ball]
    apply lt_of_le_of_lt (dist_triangle (Fin.append x (G.wide.value y)) (L.realInput x) _)
    rw [dist_eq_norm (Fin.append x (G.wide.value y))]
    linarith only [small, base]
  refine ⟨U, openU, ⟨G.box_contains, mem_ball_self (lt_min ε0 κ0)⟩, fun d => ?_⟩
  obtain ⟨M, M0, values⟩ := every d
  obtain ⟨K, K0, jets⟩ := X.square.branchFarJets_on S.contextData.regime.flag_saturated G.room G.wide M0
    values openU (G.level_nonneg.trans above) near sub
  exact G.curveJetsOn_of_far S.contextData.regime inter_subset_left above K0 jets

theorem SheetGraph.commonSweeps (G : SheetGraph X L weight) (read : X.square.CommonRegionReads)
    {C' : PacketCore G.graph.Lift F n b} (V' : ServedChart C') (slot : G.RoomSlot G.wideSheetRoom V'.chart) :
    ∃ zone, IsOpen zone ∧ Blueprint.complexify b ∈ zone ∧ ∀ bound, Series.SlotSweeps G V' zone bound := by
  obtain ⟨U, opened, centre, curve⟩ := G.commonCurveJets read
  obtain ⟨zone, op, mem, serves⟩ := G.wideChartCore_sweeps_of_curveJets S.contextData.regime opened centre
  exact ⟨zone, op, mem, fun d => Series.slotSweeps_of_preimage G V' slot (serves d (curve d))⟩

#print axioms SheetGraph.commonCurveJets
#print axioms SheetGraph.commonSweeps

end Hilbert16.CleanRoom
