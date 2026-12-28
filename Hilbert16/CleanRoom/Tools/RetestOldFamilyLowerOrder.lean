import Hilbert16.Blueprint.FlagCalculus.AngularSampleHeights
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.RetestLowerTaylorFamily
/-! # The uniform height strip for exact finite request restriction -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Filter Classical

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R W : PacketRequest m n k b} {ι : Type}

/-- The fixed common anchor lower bound and backward interval give a
uniform height strip covering the entire original angular family. -/
theorem ControlledPacketTests.exists_uniformHeight
    (A : ControlledPacketTests F b W ι) :
    ∃ V : ℝ, 0 < V ∧ ∀ i sign j z,
      z ∈ ((A.test i).geometry.room sign j).domain → |z.im| < V := by
  let V := 1+A.commonBound/Real.exp (-A.anchorFloor-W.backstep)
  refine ⟨V,by dsimp [V]; linarith [div_nonneg A.commonBound_positive.le (Real.exp_pos (-A.anchorFloor-W.backstep)).le],?_⟩
  intro i sign j z hz
  have lower : -A.anchorFloor-W.backstep ≤ z.re := by
    have starts := hz.1
    rw [(A.test i).geometry.common_start,(A.test i).geometry_backstep] at starts
    linarith [A.anchor_floor i,(A.test i).working_anchor_after_tuning]
  have estimate := A.angular_height_bound i sign j hz
  change |z.im| ≤ A.commonBound/Real.exp z.re at estimate
  exact estimate.trans_lt ((div_le_div_of_nonneg_left A.commonBound_positive.le
    (Real.exp_pos _) (Real.exp_le_exp.mpr lower)).trans_lt (by dsimp [V]; linarith))

/-- The selected old controlled family can be restricted to any smaller
request, including a lower Taylor order, with exactly the original test
restrictions and hence with the original free continuation and marks. -/
theorem ControlledPacketTests.exists_lowerRequest
    (A : ControlledPacketTests F b W ι) (h : R.Refines W) :
    ∃ D : ControlledPacketTests F b R ι,
      (∀ i, D.test i = (A.test i).weaken h) ∧ D.threshold = A.threshold := by
  obtain ⟨V,pos,height⟩ := A.exists_uniformHeight
  exact ⟨A.weakenLowerTaylor h V pos height,fun _ => rfl,rfl⟩

#print axioms ControlledPacketTests.exists_uniformHeight
#print axioms ControlledPacketTests.exists_lowerRequest

end Hilbert16.Blueprint
