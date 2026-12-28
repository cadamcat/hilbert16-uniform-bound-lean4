import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint

/-- One common anchor shift dominates the existing starts of a fixed
controlled family; it makes no assertion about returns to a smaller room.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
/- Combine start_bound and path_bound to bound each start by
max (workingAnchor - R.backstep - 2) angular.start.
The working anchors are at least -A.anchorFloor by anchor_floor and tuning.
Choose max 0 (max backstep (A.anchorFloor + angular.start + backstep + 2)).
Both entries of the maximum are below the shifted anchor's backstep. -/
theorem passiveProfile_commonShift_dominates_starts
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b}
    (A : ControlledPacketTests F b R ℕ)
    (angular : UniformFamilyControls A) (backstep : ℝ) :
    ∃ minShift : ℝ, 0 ≤ minShift ∧
      ∀ shift : ℝ, minShift ≤ shift → ∀ a : ℕ,
        (A.test a).geometry.commonStart ≤
          (A.test a).workingAnchor + shift - backstep - 2 := by
  let minShift : ℝ := max 0 (max (backstep + 2) (A.anchorFloor + angular.start + backstep + 2))
  refine ⟨minShift, le_max_left 0 _, fun shift hshift a => ?_⟩
  have hbackstep : backstep + 2 ≤ shift :=
    (le_max_left (backstep + 2) _).trans ((le_max_right 0 _).trans hshift)
  have hstart_shift : A.anchorFloor + angular.start + backstep + 2 ≤ shift :=
    (le_max_right (backstep + 2) _).trans ((le_max_right 0 _).trans hshift)
  have hstart_le : (A.test a).geometry.commonStart ≤
      max ((A.test a).workingAnchor - R.backstep) angular.start :=
    (angular.start_bound a).trans
      (max_le (max_le (angular.path_bound a) (le_max_left _ _)) (le_max_right _ _))
  have hfloor := A.anchor_floor a
  have htune := (A.test a).working_anchor_after_tuning
  have hRbackstep := R.backstep_nonnegative
  refine hstart_le.trans (max_le ?_ ?_)
  · linarith
  · linarith

end Hilbert16.OrdinaryPacketPackages
