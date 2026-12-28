import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchTestJets
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FirstBandRoots
import Hilbert16.CleanRoom.Calculus.NativePreparedMemberRoom
import Hilbert16.CleanRoom.Calculus.PreparedRoomWindowSheetsFromNative
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.ScheduledCommonBranches
import Hilbert16.CleanRoom.Calculus.ScheduledCommonEquations
import Hilbert16.CleanRoom.Calculus.ScheduledCommonFar
import Hilbert16.CleanRoom.Calculus.ScheduledCommonFrame
import Hilbert16.CleanRoom.Calculus.ScheduledCommonPoints
import Hilbert16.CleanRoom.Calculus.ScheduledCommonServices
import Hilbert16.CleanRoom.Calculus.ScheduledCommonSheets
import Hilbert16.CleanRoom.Calculus.ScheduledCommonSuccessor
import Hilbert16.CleanRoom.Calculus.ScheduledFrameRooms
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SheetReads
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSlotSlow
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The common root comparison of a solved member

Use one neighborhood for the real branch and the two sheet
readings. Only the required jets, lead and side weight depend
on the member's Taylor order.
Source: `04-calculus.tex:223–231,795–869,927–939,971–996,1060–1087`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SheetGraph

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination JointGrowth

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {X : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P}
  {weight ρ : ℝ} {near : Set (ComplexSpace (n + q))}

def CommonMemberRoots (G : SheetGraph X L weight) (ρ : ℝ) : Prop :=
  ∃ (cap : Fin m → ℝ) (rootsRoom U : Set (Space n)), (∀ j, 0 < cap j) ∧ IsOpen U ∧ b ∈ U ∧
    U ⊆ rootsRoom ∧ ∀ J : ℕ, G.order + 3 < J + 3 → G.centre.broad < J + 3 →
      ∃ (reserve : ℝ) (reserve0 : 0 ≤ reserve) (rootJets branchJets : ℕ),
        X.square.BranchTestJetsIn G.room G.wide (J + 2) U branchJets ρ ∧
        ∀ W : PacketRequest m (n + q) k (Fin.append b u), (∀ j, W.maximumJoinEpsilon j ≤ cap j) →
          ∃ side : ℝ, ∀ cut : ℝ,
            G.PreparedRoomWindowSheetsAtCutWithReference G.wideSheetRoom W (J + 3) (G.order + 3)
              cut rootsRoom side cap rootJets ρ 0 reserve reserve0

theorem commonMemberRoots (G : SheetGraph X L weight) (weight0 : 0 ≤ weight)
    (fixed : CommonFrameRooms V near) (equations : CommonEquationSelections S V)
    (mark : G.old = V.mark) (wide : G.power = V.power) (order : V.order ≤ G.order)
    (ρ0 : 0 < ρ) (seams : LimitSeamsWithin P ρ) : G.CommonMemberRoots ρ := by
  have points := equations.points fixed.service X
  have roots := G.commonBranchServices fixed equations mark wide order weight0 G.outer_side G.side_top
    (G.outer_large.trans G.outer_side).le
  have reads : G.CommonBranchServices 0 4 3 := G.commonBranchServices fixed equations mark wide order
    (by norm_num) (by norm_num) le_rfl (by norm_num)
  obtain ⟨cap, rootRoom, pos, opened, centre, atOrder⟩ := G.commonReferencedSheets G.wideSheetRoom points
    (G.commonBranchWindows roots) (G.commonBranchWindows reads) ρ0 seams
  obtain ⟨U, openU, inU, branchAt⟩ := points.branch S.contextData.regime G.level_nonneg
    G.wideChartCore_free_inside G.room G.wide ρ0
  refine ⟨cap, rootRoom, U ∩ rootRoom, pos, openU.inter opened, ⟨inU, centre⟩, inter_subset_right,
    fun J mid deep => ?_⟩
  obtain ⟨reserve, reserve0, jets, serve⟩ := atOrder (J + 3) mid deep
  obtain ⟨branchJets, branch⟩ := branchAt (J + 2)
  refine ⟨reserve, reserve0, jets, branchJets, ?_, serve⟩
  intro R ι A jet taylor tuned
  obtain ⟨K, H, K0, common, read⟩ := branch A jet taylor tuned
  exact ⟨K, H, K0, common, fun i t cut ready inRoom => read i t cut ready inRoom.1⟩

#print axioms commonMemberRoots

end Hilbert16.CleanRoom.SheetGraph
