import Hilbert16.CleanRoom.Calculus.FormationPreparedJoint
import Hilbert16.CleanRoom.Calculus.ContinuationNewCertification
import Hilbert16.CleanRoom.Tools.PreparedMemberContinuation
import Hilbert16.CleanRoom.Tools.JointLawFrameContinuation
import Hilbert16.CleanRoom.Calculus.PreparedRouteCanonicalRecord
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedAnnouncements
import Hilbert16.CleanRoom.Calculus.ChartCarriedPlans
/-! # Selecting common answers over a scheduled context plan -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {D : PacketData C}
  {S : PreparedListAnswerData V L G} {R : PacketRequest m n k b}

/-- One numerical answer of the announced class pays the entire
context plan, including its words and the same selected joins.
Source: `03-separation.tex:91–112,142–147`; `04-calculus.tex:34–77,223–241`. -/
structure ScheduledContextAnswer (S : PreparedListAnswerData V L G) (D : PacketData C)
    (R : PacketRequest m n k b) where
  answer : S.Answer
  working : PacketRequest m n k b
  on : S.On answer univ
  common : ∀ e, (S.working answer).member e = working
  native : PaysFiniteRequest (D.plan R).working working
  joins : working.retainedJoins = R.retainedJoins

/-- Fitting the answer to the native plan keeps its numerical controls.
Source: `04-calculus.tex:34–77,223–241,795–817`. -/
theorem ScheduledContextAnswer.fits (a : ScheduledContextAnswer S D R) :
    (D.plan R).working.Refines (a.working.withItems (D.plan R).working) := by
  obtain ⟨_, retained, _, _, side, angle, _, _, jet, taylor, backstep, small, large, _⟩ := a.native.refines
  exact ⟨Subset.rfl, retained, Subset.rfl, fun _ h => h, side, angle, fun _ h => h, Subset.rfl,
    jet, taylor, backstep, small, large, fun _ h => h⟩

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
