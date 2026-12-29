import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.Calculus.CappedOldAnswerClass
import Hilbert16.CleanRoom.Calculus.PreparedFittedSolvedAnswer
import Hilbert16.CleanRoom.Calculus.SolvedInitialFitted
/-! # The initial selector of the prepared fitted solve -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}
  {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  (law : PreparedListAnswers (V.restrict frameCut) old g) {G : LiftedImplicitGraph S R B}
  {C' : PacketCore G.Lift F n b} (X : SolvedMembers G old C') (V' : ServedChart C')
  (g' : Fin v → PacketRequest m n k b → ℝ) (kept : KeptItems m v)

local notation "lists" => solvedLists (X.withOperandRoot true) kept

/-- The selected answer retains its fitted neighbourhood. -/
abbrev SelectedNativeFittedAnswer :=
  Σ near : {U : Set (ComplexSpace n) // IsOpen U ∧ Blueprint.complexify b ∈ U},
    PreparedFittedSolvedAnswer law X V' g' kept near.1

end Hilbert16.CleanRoom.Series
