import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.SolvedList
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The law of the solved list

A solved list carries the law of the finite list of its members over a served chart of its frame, with one
neighbourhood, one coherence order and rooms served below one ceiling of the angles, a regime of its frame, and its frame
among its members. So it has the law of a list.
Source: `03-separation.tex:78–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,210–241,1068–1105`. -/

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

/-- The solved list has the law of a list over the frame of its first member.
Source: `04-calculus.tex:34–77,210–241,1068–1105`. -/
theorem listedLaw : JointGrowth.ListedLaw (Z.core 0) Z.atoms :=
  ⟨Z.chart, Z.near, Z.order, Z.law, Z.one, Z.regime, 0, rfl⟩

end SolvedList

#print axioms SolvedList.listedLaw

end Hilbert16.CleanRoom
