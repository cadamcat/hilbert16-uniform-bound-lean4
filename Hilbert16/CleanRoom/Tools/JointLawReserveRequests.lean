import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.BackstepFamilyBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
/-! # Admission requests for literal readings -/

set_option autoImplicit false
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

private theorem weaken_cast_eq_self {Q W : PacketRequest m n k b} (same : Q = W)
    (fit : W.Refines Q) (order : W.taylorOrder = Q.taylorOrder)
    (A : ControlledPacketTests F b W ι) :
    (same.symm ▸ A : ControlledPacketTests F b Q ι).weaken fit order = A := by
  subst Q
  exact family_self A

/-- At reserve zero the admission request and the literal reading agree.
Source: `04-calculus.tex:42–58`. -/
theorem reading_zero (A : ControlledPacketTests F b W ι) :
    let B : ControlledPacketTests F b (replyReferenceRequest W 0 le_rfl) ι := (replyReferenceRequest_zero W).symm ▸ A
    B.weaken (refines_replyReference W (reserve := 0) le_rfl) rfl = A :=
  weaken_cast_eq_self (replyReferenceRequest_zero W) _ _ A

#print axioms refines_replyReference
#print axioms reading_zero

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
