import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.Pending.BackstepFamilyBounds
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
/-! # Admission requests for literal readings -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {W : PacketRequest m n k b} {ι : Type}

def replyReferenceRequest (W : PacketRequest m n k b) (reserve : ℝ) (nonnegative : 0 ≤ reserve) :
    PacketRequest m n k b :=
  W.withBackstep (W.backstep + reserve) (le_add_of_nonneg_right nonnegative)

theorem refines_replyReference (W : PacketRequest m n k b) {reserve : ℝ} (nonnegative : 0 ≤ reserve) :
    W.Refines (replyReferenceRequest W reserve nonnegative) :=
  ⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl, fun _ => le_rfl,
    fun _ h => h, subset_rfl, le_rfl, le_rfl, le_add_of_nonneg_right nonnegative, subset_rfl, subset_rfl, fun _ h => h⟩

theorem replyReferenceRequest_zero (W : PacketRequest m n k b) :
    replyReferenceRequest W 0 le_rfl = W := by
  unfold replyReferenceRequest
  simpa only [add_zero] using withBackstep_own W

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
