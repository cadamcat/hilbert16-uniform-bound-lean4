import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedGrowthPrice
import Hilbert16.CleanRoom.Calculus.SolvedGrowthTailPlan
import Hilbert16.CleanRoom.Calculus.SolvedMemberChoices
import Hilbert16.CleanRoom.Calculus.SolvedMemberPays
import Hilbert16.CleanRoom.Calculus.SolvedMemberSettings
import Hilbert16.CleanRoom.Calculus.SolvedTailRequests
import Hilbert16.CleanRoom.Calculus.SolvedTerminalMargin
import Hilbert16.CleanRoom.Calculus.TerminalBounds
import Hilbert16.CleanRoom.Calculus.TrialSheetReads
/-! # The common Jacobian bound and fixed growth prices of a solved list

Choose the regularity constant of the limiting Jacobian and the settings
of the members before the list receives requests. The growth price then
reads only each finite request's shape.
Source: `04-calculus.tex:210–241,839–869,943–977,1086–1105`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {Co : PacketCore Tag F (n + q) (Fin.append b u)} {old : Fin v → FrameAtom Co}
  {C' : PacketCore G.Lift F n b} {X : SolvedMembers G old C'} {e : Fin v}

namespace MemberSetting

variable (M : MemberSetting X e) (equations : Fin q → Fin v) (ctx : Fin v)
  (g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ)

/-- The selected price uses the actual owning symbols at the limiting Jacobian. -/
abbrev solvedPrice : PacketRequest m n k b → ℝ :=
  let J := limitJacobian P
  M.growthPrice J equations ctx (M.paidSymbolSet J) (M.paidSymbolSet_free J) (M.paidSymbolSet_band J)
    g (M.growthTails J).growthRequest

/-- The corresponding kept demands are fixed with the same symbols. -/
abbrev solvedKept : MemberKept m v :=
  let J := limitJacobian P
  M.memberKept J equations ctx (M.paidSymbolSet J) (M.paidSymbolSet_free J) (M.paidSymbolSet_band J)

theorem solvedPrice_sameShape {Q Q' : PacketRequest m n k b} (same : Q.SameGrowthShape Q') :
    M.solvedPrice equations ctx g Q = M.solvedPrice equations ctx g Q' :=
  M.growthPrice_sameShape _ equations ctx _ _ _ g _ same

end MemberSetting

/-- All members use one regularity bound for the limiting Jacobian. -/
theorem exists_solved_settings (frameCut : PacketRestriction S.context Co) (X : SolvedMembers G old C') :
    ∃ (M : ∀ e, MemberSetting X e) (η : ℝ), 0 < η ∧
      ∀ e, RegularBelow S (limitJacobian P) (M e).c₀ η := by
  obtain ⟨c, c0, η, η0, regular⟩ := exists_regularBelow S (limitJacobian P)
  choose M same using fun e => exists_memberSetting frameCut X e c0
  exact ⟨M, η, η0, fun e => (same e).symm ▸ regular⟩

#print axioms MemberSetting.solvedPrice_sameShape
#print axioms exists_solved_settings

end Hilbert16.CleanRoom.Series
