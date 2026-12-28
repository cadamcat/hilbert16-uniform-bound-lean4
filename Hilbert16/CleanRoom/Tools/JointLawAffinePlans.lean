import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawAffineResponse
import Hilbert16.CleanRoom.Tools.JointLawOperationPlans
import Hilbert16.OrdinaryPacketPackages.Affine.Availability
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Jets
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Words
/-! # The request selected before an affine joint family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b c : Space n}
  (L : Space n ≃L[ℝ] Space n) {C : PacketCore Tag F n b}
  {Y : Fin s → FrameAtom C} {R : PacketRequest m n k c} {D : DatumFamily Y}

/-- The selected old requests lie in the image of the request push, with the canonical
visible preimages. -/
def AffineRequestSelection (old : RequestSelection D (pushRequest b c L R)) : Prop :=
  ∀ e, pushRequest b c L (pullRequest b c L (old.requests e)) = old.requests e

/-- If the selected requests have those preimages, the literal affine datum plans share the
pull of the original working request and its Taylor order. -/
theorem affine_selected_plans (old : RequestSelection D (pushRequest b c L R))
    (aligned : AffineRequestSelection L old) :
    R.Refines (pullRequest b c L old.working) ∧
      (∀ e, R.Refines (pullRequest b c L (old.requests e))) ∧
      ∀ e,
        let plan := pullPlans b c L (D e).plan (pullRequest b c L (old.requests e))
        plan.working.Refines (pullRequest b c L old.working) ∧
          plan.working.taylorOrder = (pullRequest b c L old.working).taylorOrder := by
  refine ⟨(refines_pull_push (L := L) R).trans (pullRequest_refines old.refines),
    fun e => (refines_pull_push (L := L) R).trans (pullRequest_refines (old.asks e)), ?_⟩
  intro e
  let request := pushRequest b c L (pullRequest b c L (old.requests e))
  change (pullRequest b c L ((D e).plan request).working).Refines (pullRequest b c L old.working) ∧
    (pullRequest b c L ((D e).plan request).working).taylorOrder = (pullRequest b c L old.working).taylorOrder
  dsimp only [request]
  rw [aligned e]
  exact ⟨pullRequest_refines (old.fits e), old.order e⟩

/-- The common plan can need an old derivative which disappears on the round trip. -/
theorem old_word_excluded_from_roundtrip (Q : PacketRequest m n k b)
    (v : List (ComplexDerivativeSlot (n + k))) (demanded : v ∈ Q.derivatives)
    (extra : ∀ w, wordCoeff L w v ≠ 0 → ∃ u, u ∉ Q.derivatives ∧ wordCoeff L w u ≠ 0) :
    pushRequest b c L (pullRequest b c L Q) ≠ Q := by
  intro same
  have mapped : v ∈ pushWords L (pullWords L Q.derivatives) := by
    change v ∈ (pushRequest b c L (pullRequest b c L Q)).derivatives
    rwa [same]
  obtain ⟨w, hw, coefficient⟩ := (mem_pushWords L).mp mapped
  obtain ⟨u, missing, present⟩ := extra w coefficient
  exact missing ((mem_pullWords L).mp hw |>.2 ((mem_expandSet L).mpr present))

#print axioms affine_selected_plans
#print axioms old_word_excluded_from_roundtrip

end Hilbert16.CleanRoom.JointGrowth
