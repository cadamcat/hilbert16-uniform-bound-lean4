import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedSheetsAtMarks
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The band germs of members of a solved list

The frame of each member uses the pulled backgrounds and logarithms.
The lift of a flag evaluation is consequently the path mark for
every choice of its ordinary coefficient domains.
Source: `04-calculus.tex:90–109,223–241,905–939,998–1004`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ} (G : SheetGraph X L weight)
  {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {old : Fin v → FrameAtom Ko}
  {Z : PacketCore G.graph.Lift F n b}

/-- Every reply seed for a solved member reads the same germs in both
directions at the mark of its own path. -/
theorem _root_.Hilbert16.CleanRoom.SheetGraph.solvedMemberGerms
    (members : SolvedMembers G.graph old Z) (V' : ServedChart Z)
    (background : ∀ sign (j : Fin m), Z.background sign j j =
      (G.graph.atDepth sign j.castSucc).pullback G.graph.erase (S.context.background sign j j))
    (marks : V'.mark = fun φ sign j => pathMark G.old S.context.firstBand φ sign j)
    (room : V'.chart.realDomain ⊆ G.wideChartCore.realDomain)
    (lists : Fin v → ItemDomainLists m n b) (e : Fin v)
    {Q c : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b c ι)
    (carried : V'.carrier.Carries A)
    (seed : ∀ i, PacketFlagEvaluation (members.atom lists e).core ((A.withItems Q).test i)) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain → H.Ready (A.test i).path z.re →
        SameGerms (members.atom lists e).core sign j ((seed i).lift sign j) (V'.mark (A.test i).path.freeLog sign j)
            ((A.test i).input z) ∧
        SameGerms (members.atom lists e).core sign j (V'.mark (A.test i).path.freeLog sign j) ((seed i).lift sign j)
            ((A.test i).input z) := by
  have picked : V'.carrier.Carries (A.withItems Q) :=
    ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
  exact G.germs_of_background V' (members.atom lists e).background_frame.symm
    (members.atom lists e).logarithm_frame.symm background marks room (A.withItems Q) picked seed

#print axioms Hilbert16.CleanRoom.SheetGraph.solvedMemberGerms

end Hilbert16.CleanRoom.Series
