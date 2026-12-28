import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.ScheduledChildCut
import Hilbert16.CleanRoom.Calculus.WindowDatumAdmissionExact
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowLowerAdmission
import Hilbert16.CleanRoom.Calculus.WindowReadingCut
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
/-! # A common earlier frame for different datum reserves -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {order : ℕ}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ}
  {n₀ : ℕ} {b₀ : Space n₀} {R : PacketRequest m n₀ k b₀} {ι : Type}
  {A : ControlledPacketTests F b₀ R ι} {X : WindowFrameTrials C near order A}

/-- Read a common earlier frame through the datum's own reserve before
reading its working request. The longer serving pays the entire difference
of cuts and retains the original target points and marks.
Source: `04-calculus.tex:42–77,223–241,795–869`. -/
theorem WindowFrameServing.exists_admittedReading_fromCommonReserve
    (D : PacketData Out) (Q : ChildCut m k b) {padding : ℝ} (padding0 : 0 ≤ padding)
    (long : WindowFrameServing C mark power (Q.working.familyAdmission padding padding0) X)
    (enough : Q.reserve ≤ padding)
    (late : ∀ i, (long.actual.test i).workingAnchor - Q.working.backstep < (X.point i).re)
    (carried : ChartCarries C power long.actual)
    (carry : ∀ B : ControlledPacketTests F b
        (Q.working.familyAdmission (Q.reserve) (Q.nonnegative)) ι,
      ChartCarries C power B → D.carrier.Carries B) :
    ∃ reading : WindowFrameServing C mark power Q.working X,
      Q.Admits D reading.actual ∧
      (∀ i, (reading.actual.test i).geometry.commonStart = (long.actual.test i).geometry.commonStart + padding) ∧
      (∀ i, (reading.actual.test i).path = (long.actual.test i).path) ∧
      (∀ i, (reading.seed i).lift = (long.seed i).lift) := by
  let W := Q.working
  let r := Q.reserve
  have r0 : 0 ≤ r := Q.nonnegative
  have shorter : (W.familyAdmission r r0).Refines (W.familyAdmission padding padding0) :=
    (W.refines_familyAdmission padding0).extend_readingBackstep
      (le_add_of_nonneg_right r0) (by
        change W.backstep + Q.reserve ≤ W.backstep + padding
        linarith)
  have past (i : ι) : (long.actual.test i).workingAnchor - (W.familyAdmission r r0).backstep < (X.point i).re :=
    (sub_le_sub_left (le_add_of_nonneg_right r0) _).trans_lt (late i)
  let earlier := long.atRefinedCut shorter rfl rfl rfl past
  have earlierHeld : D.carrier.Carries earlier.actual :=
    carry _ (CarriedFamily.weaken carried shorter (fun _ => rfl))
  let fit := W.refines_familyAdmission r0
  let reading := earlier.atReadingCut (reserve0 := r0) fit late
  have admission := earlier.admits_atChildCut D Q late earlierHeld
  refine ⟨reading, admission.1, fun i => ?_, fun _ => rfl, fun _ => rfl⟩
  rw [admission.2 i, (earlier.actual.test i).geometry_backstep, (long.actual.test i).geometry_backstep]
  change (long.actual.test i).workingAnchor - (W.backstep + r) + r =
    (long.actual.test i).workingAnchor - (W.backstep + padding) + padding
  ring

#print axioms WindowFrameServing.exists_admittedReading_fromCommonReserve

end Hilbert16.CleanRoom
