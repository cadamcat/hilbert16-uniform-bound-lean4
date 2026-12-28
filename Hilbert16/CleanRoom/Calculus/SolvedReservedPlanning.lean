import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedLater
import Hilbert16.CleanRoom.Calculus.SolvedReservedAnswer
import Hilbert16.CleanRoom.Calculus.SolvedRootRepresentative
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The finite plan of the selected reserved answer -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {Ko : PacketCore Tag F (n + q) (Fin.append b u)}
  {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ} {D : ListAnswers (V.restrict frameCut) old g}
  {C' : PacketCore G.Lift F n b} {V' : ServedChart C'} (X : SolvedMembers G old C') (central : Bool)
  {g' : Fin v → PacketRequest m n k b → ℝ} {near : Set (ComplexSpace n)} {kept : KeptItems m v}

/-- The next finite request uses the actual selected root plan.
Source: `04-calculus.tex:34–77,95–109,141–158,223–241`.
-/
def SolvedReservedAnswer.toRootPlan
    (a : SolvedReservedAnswer D (X.withOperandRoot central).atom V' g' (solvedLists (X.withOperandRoot central) kept) near kept) :
    RootSolvedAnswerPlan D X central near kept where
  old := a.old
  on := a.on
  working := a.working
  part := a.part
  closed := a.closed
  ordinary := a.ordinary
  fits := a.fits
  roomIn := a.roomIn
  side := a.side
  jets := a.jets
  follows := a.follows
  joins := a.joins
  asked := a.asked

#print axioms SolvedReservedAnswer.toRootPlan

end Hilbert16.CleanRoom.Series
