import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ListedLaw
import Hilbert16.CleanRoom.Calculus.ListedRecuts
import Hilbert16.CleanRoom.Calculus.SolvedList
import Hilbert16.CleanRoom.Calculus.SolvedListedJoint
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
/-! # The joint law of a listed law and the record of every solved list

The law of a list gives its joint law (`ListedLaw.jointLaw`), and every solved list is recorded with the joint law of
its law of a list (`SolvedListsRecorded.of_law`). So the two records of the calculation which read them hold
unconditionally: `JointGrowth.listedJoint` and `solvedListsRecorded`.
Source: `04-calculus.tex:34–77,210–241,407–432`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

/-- The law of a list gives the joint law of the list, for every list.
Source: `04-calculus.tex:34–77,223–241,407–432`. -/
theorem JointGrowth.listedJoint : JointGrowth.ListedJoint :=
  fun _ h => h.jointLaw

/-- Every solved list is recorded.
Source: `04-calculus.tex:34–77,210–241,407–432`. -/
theorem solvedListsRecorded : SolvedListsRecorded :=
  SolvedListsRecorded.of_law

#print axioms JointGrowth.listedJoint
#print axioms solvedListsRecorded

end Hilbert16.CleanRoom
