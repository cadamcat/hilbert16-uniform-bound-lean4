import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ListedLaw
import Hilbert16.CleanRoom.Calculus.SolvedList
import Hilbert16.CleanRoom.Calculus.SolvedListedLaw
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
/-! # The joint law of the solved list

The law of a list of the solved list gives the joint law of its members and the law of its recuts, so the solved list
is recorded with it.
Source: `04-calculus.tex:34–77,210–241,407–432`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch R.problem}

namespace SolvedList

variable {G : LiftedImplicitGraph S R branch} {s : ℕ} [NeZero s]
  {old : Fin s → RealPacketField Tag F (n + q) (Fin.append b u)} (Z : SolvedList G old)

/-- The solved list is listed with its joint law, from the law of the list.
Source: `04-calculus.tex:34–77,210–241,407–432`. -/
theorem listed_of_law : JointGrowth.Listed (Z.core 0) Z.core :=
  JointGrowth.Listed.of_joint _ (fun i => (Z.domain i).symm.subset) Z.listedLaw.jointLaw

/-- The solved list is recorded, from the law of the list.
Source: `04-calculus.tex:34–77,210–241,407–432`. -/
theorem recorded_of_law : JointGrowth.Recorded (Z.core 0) Z.core :=
  JointGrowth.Recorded.of_law Z.atoms (fun i => (Z.domain i).symm.subset) Z.listedLaw Z.listedLaw.recuts
    Z.listedLaw.jointLaw

end SolvedList

/-- Every solved list is recorded with the joint law of its law of a list.
Source: `04-calculus.tex:34–77,210–241,407–432`. -/
theorem SolvedListsRecorded.of_law : SolvedListsRecorded := fun Z => Z.recorded_of_law

#print axioms SolvedList.listed_of_law
#print axioms SolvedList.recorded_of_law
#print axioms SolvedListsRecorded.of_law

end Hilbert16.CleanRoom
