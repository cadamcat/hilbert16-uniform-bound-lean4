import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.FreeRuleAvailability
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.FamilyCapControl
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.CoupledFamily
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Evaluation
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Family
/-!
# A common later working anchor with unchanged coupled functions

The actual paths, angular geometry, independent inputs and lifted functions
are retained. Every member's working anchor and backstep move by the same
constant, so its window start is unchanged.
Source: 03-separation.tex:91–112,959–977,1243–1256,1380–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies.AnchorShift

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- Each test with its working anchor and its backstep both moved by `d`: the window start,
the angular geometry and all functions are unchanged. -/
def shiftedTests (A : ControlledPacketTests F b R ι) (d : ℝ) (hd : 0 ≤ d) :
    ι → PacketTest F n b (R.withBackstep (R.backstep + d) (le_add_of_nonneg_right hd)) :=
  fun i =>
    { path := (A.test i).path
      ordinary := (A.test i).ordinary
      workingAnchor := (A.test i).workingAnchor + d
      working_anchor_after_tuning :=
        (A.test i).working_anchor_after_tuning.trans (le_add_of_nonneg_right hd)
      geometry := (A.test i).geometry
      geometry_order := (A.test i).geometry_order
      side_weight_guard := (A.test i).side_weight_guard
      join_epsilon_guard := (A.test i).join_epsilon_guard
      full_ordinary_range := fun sign j z hz hf =>
        (A.test i).full_ordinary_range sign j z hz (by
          change (A.test i).workingAnchor + d - (R.backstep + d) ≤ z.re at hf
          linarith)
      backstep_room := by
        change (A.test i).ordinary.start ≤ (A.test i).workingAnchor + d - (R.backstep + d)
        linarith [(A.test i).backstep_room]
      path_backstep := by
        change (A.test i).path.start ≤ (A.test i).workingAnchor + d - (R.backstep + d)
        linarith [(A.test i).path_backstep]
      geometry_backstep := by
        change (A.test i).geometry.commonStart =
          (A.test i).workingAnchor + d - (R.backstep + d)
        rw [(A.test i).geometry_backstep]
        ring }

abbrev shiftedFamily (A : ControlledPacketTests F b R ι) (d : ℝ) (hd : 0 ≤ d) :=
  transportControlledPacketTests A (shiftedTests A d hd)
    (fun _ => rfl) (fun _ => rfl) (fun _ => HEq.rfl)
    (A.cap_control.reindex id (fun _ => rfl)
      (fun i => (show (A.test i).workingAnchor - R.backstep =
        (A.test i).workingAnchor + d - (R.backstep + d) by ring).le))

abbrev shiftedEvaluation {A : ControlledPacketTests F b R ι}
    (E : ∀ i, PacketEvaluation C (A.test i)) (d : ℝ) (hd : 0 ≤ d) :
    ∀ i, PacketEvaluation C ((shiftedFamily A d hd).test i) :=
  fun i => transportPacketEvaluation (T := A.test i) (U := shiftedTests A d hd i)
    rfl rfl HEq.rfl (E i)

def shiftedCoupled {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
    (G : CoupledFamily A E p ell) (d : ℝ) (hd : 0 ≤ d) :
    CoupledFamily (shiftedFamily A d hd) (shiftedEvaluation E d hd) p ell :=
  copyCoupledFamily G (shiftedTests A d hd)
    (fun _ => rfl) (fun _ => rfl) (fun _ => HEq.rfl)
    (A.cap_control.reindex id (fun _ => rfl)
      (fun i => (show (A.test i).workingAnchor - R.backstep =
        (A.test i).workingAnchor + d - (R.backstep + d) by ring).le))
    (fun i => (show (A.test i).workingAnchor - R.backstep =
      (A.test i).workingAnchor + d - (R.backstep + d) by ring).le)

/-- The original continuation rules already supply the preceding free rule. -/
theorem preceding_free_rules (A : ControlledPacketTests F b R ι) (p : Fin m) :
    A.PrecedingFreeRules p := by
  intro i _ t _
  exact (A.free_rules i).exists_freeNodeRule t

end Hilbert16.PackageProofs.FirstLeafTargetFamilies.AnchorShift
