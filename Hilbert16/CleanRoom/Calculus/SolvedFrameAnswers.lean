import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.Calculus.SolvedList
/-! # Answered requests over one frame

The answered requests of a list over a served chart of a frame are answered requests over every core with this frame:
the members, their requests, their cuts, rooms and columns are the same, and the replies on a family which the chart
carries are the replies of the same family. So the answered law of the solved list may be read over the first solved
member, whose frame is the frame of the solved members.
Source: `03-separation.tex:91–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,95–134,223–241`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {T : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n} {C D : PacketCore T F n b} {ι : Type}

/-- Joint estimates of scalars over one frame are joint estimates over every core with this frame. -/
def SameFrame.ownEstimates (h : SameFrame C D) {W : ListRequest m n k v b} {A : ControlledPacketTests F b W.controls ι}
    {L : Fin v → FrameAtom C} (J : OwnEstimates W A L) : OwnEstimates W A fun e => h.atom (L e) where
  evaluation := J.evaluation
  bounds := J.bounds
  threshold := J.threshold
  threshold_expressions := J.threshold_expressions
  bounds_ready := J.bounds_ready
  bounds_rates := J.bounds_rates
  joinWeight := J.joinWeight
  joinWeight_nonnegative := J.joinWeight_nonnegative
  join_room := J.join_room
  own_losses := J.own_losses
  cross_losses := J.cross_losses
  safe_columns := J.safe_columns
  cutoff_sources := J.cutoff_sources
  cutoff_control := J.cutoff_control

/-- The reply of scalars over one frame is a reply over every core with this frame. -/
theorem SameFrame.listReply (h : SameFrame C D) {W : ListRequest m n k v b} {A : ControlledPacketTests F b W.controls ι}
    {L : Fin v → FrameAtom C} {cuts : ∀ e, WorkingCuts (L e).core (W.member e)}
    {seed : ∀ e i, PacketFlagEvaluation (L e).core ((A.withItems (W.items e)).test i)}
    {G : Fin v → PacketRequest m n k b → ℝ} {Good : (Bool → Fin m → T) → Option (Fin m) → Set (Space (n + k))}
    (reply : ListReply W A L cuts seed G Good) : ListReply W A (fun e => h.atom (L e)) cuts seed G Good := by
  obtain ⟨J, rest⟩ := reply
  exact ⟨h.ownEstimates J, rest⟩

end Hilbert16.CleanRoom.Series
