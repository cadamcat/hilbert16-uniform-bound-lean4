import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.Calculus.SolvedLater
import Hilbert16.CleanRoom.Calculus.PreparedSheetReference
import Hilbert16.CleanRoom.Calculus.SolvedAnswerCofinalColumns
import Hilbert16.CleanRoom.Calculus.SolvedMemberPaysFor
/-! # Fitting the later solved request in its selected trial room -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}

/-- Fit a selected later reply into its trial neighbourhood at its chosen
working controls. When the reserved neighbourhood covers the caller's fitted
room, the construction keeps the caller's room.
Source: `03-separation.tex:91–112`; `04-calculus.tex:42–77`. -/
theorem exists_fittedLaterTrialRoom {U near : Set (ComplexSpace n)} {keep : Prop}
    {O : PacketRequest m (n + q) k (Fin.append b u)} {side : ℝ} {jets : ℕ} {c : PacketRequest m n k b}
    (fit : FollowsControls G U O side jets c) (opened : IsOpen near) (germ : Blueprint.complexify b ∈ near)
    (coverage : keep → closure c.ordinary.larger ⊆ near) :
    ∃ small : OrdinaryRoom n b, small.smaller ⊆ c.ordinary.smaller ∧ small.larger ⊆ c.ordinary.larger ∧
      (keep → small = c.ordinary) ∧ FollowsControls G near O side jets (c.withRoom small) := by
  classical
  by_cases kept : keep
  · exact ⟨c.ordinary, subset_rfl, subset_rfl, fun _ => rfl, { fit with close := coverage kept }⟩
  · obtain ⟨small, inner, outer, closed, _⟩ :=
      exists_room_within ([] : List (PacketCore Tag F n b)) c c.ordinary opened germ
    obtain ⟨r, positive, ball, room⟩ := fit.room
    exact ⟨small, inner, outer, fun h => (kept h).elim, { fit with
      close := closed
      room := ⟨r, positive, ball, fun t ht => room t (closure_mono outer ht)⟩ }⟩

variable
  {V : ServedChart S.context} {Ko : PacketCore Tag F (n + q) (Fin.append b u)}
  {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ} {D : ListAnswers (V.restrict frameCut) old g}
  {C' : PacketCore G.Lift F n b} {X : SolvedMembers G old C'} {central : Bool}
  {near U : Set (ComplexSpace n)} {kept : KeptItems m v}

end Hilbert16.CleanRoom.Series
