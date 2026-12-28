import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FirstBandRoots
import Hilbert16.CleanRoom.Calculus.NativeWindowFrameClassDefs
import Hilbert16.CleanRoom.Calculus.NativeWindowFrameClasses
import Hilbert16.CleanRoom.Calculus.PreparedWindowComparisonAtCut
import Hilbert16.CleanRoom.Calculus.PreparedWindowSchedules
import Hilbert16.CleanRoom.Calculus.RecordedPathComparison
import Hilbert16.CleanRoom.Calculus.SelectedWindowEquationSchedule
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowPathServingFromNative
import Hilbert16.CleanRoom.Calculus.WindowPreparedComparison
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The recorded comparison using the frame classes of its chosen requests -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint JointGrowth

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q} {b₀ : Space n₀}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}
  {S : RealSquarePacketSystem P} {W : WideChart S.context} {X : WideSquare S W}
  {L : OrdinaryImplicitLimit P} {weight : ℝ}

/-- The selected old frame classes and scalar replies prepare the branch
windows at their common finite orders and angles.
Source: `03-separation.tex:91–147,191–205`; `04-calculus.tex:34–77,795–855`. -/
theorem preparedWindowBranchSchedule_of_nativeFrameClasses
    (X : WideSquare S W) (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square)
    (B : RealOrdinaryBranch room.problem) {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order J : ℕ} (orders : order ≤ J) (order7 : 7 ≤ order) {power weight₀ power₀ outer : ℝ}
    (weight0 : 0 ≤ weight₀) (strict : outer < power₀) (top : power₀ ≤ 4) (low : 2 ≤ power₀)
    {depth : RayDepth W.chart} (words : ℕ) (frame : NativeWindowFrameClasses W mark order power depth)
    (native : NativeWindowEquationSelections S W mark power words) :
    PreparedWindowBranchSchedule X room B mark J power weight₀ power₀ outer words Finset.univ := by
  obtain ⟨paidOrder, cap, cap0, span, step, span0, step0, _, _, _, _, selected⟩ :=
    exists_nativeWindowEquationServices_of_frameClasses anchors order7 weight0 strict top low words frame native
  refine preparedWindowBranchSchedule_of_selectedServices X anchors room B orders span0 step0 words paidOrder
    Finset.univ cap cap0 ?_
  intro β angles positive below
  obtain ⟨service, _, _, _, _⟩ := selected β positive below
  exact ⟨service⟩

/-- The comparison picks its two finite branch schedules before the
controlled families in the selected request classes are given.
Source: `04-calculus.tex:36–77,662–694,795–1004`. -/
theorem SheetGraph.windowPathServed_of_nativeFrameClasses (G : SheetGraph X L weight)
    {broad identify : ℕ} (broad0 : G.order + 3 ≤ broad) (identify0 : broad ≤ identify)
    (weight0 : 0 ≤ weight) {depth : RayDepth W.chart}
    (frame : NativeWindowFrameClasses W G.old G.order G.power depth)
    (native : ∀ words, NativeWindowEquationSelections S W G.old G.power words) :
    WindowPathServed G.graph broad identify G.comparisonMarking := by
  refine G.windowPathServed_of_schedules broad0 identify0 (fun accuracy r => ?_) (fun accuracy r T => ?_)
  · exact preparedWindowBranchSchedule_of_nativeFrameClasses X S.contextData.regime G.room G.wide le_rfl G.sharp
      weight0 G.outer_side G.side_top (by linarith [G.outer_large, G.outer_side]) _ frame (native _)
  · exact preparedWindowBranchSchedule_of_nativeFrameClasses X S.contextData.regime G.room G.wide le_rfl G.sharp
      (by norm_num) (by norm_num) (le_refl 4) (by norm_num) _ frame (native _)

#print axioms preparedWindowBranchSchedule_of_nativeFrameClasses
#print axioms SheetGraph.windowPathServed_of_nativeFrameClasses

end Hilbert16.CleanRoom
