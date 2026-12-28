import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledChildCut
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowReadingCut
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.RequestRooms.AngularRooms
/-! # The reading cut of a reserved datum frame -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {order : ℕ}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ}
  {n₀ : ℕ} {b₀ : Space n₀} {R : PacketRequest m n₀ k b₀} {ι : Type}
  {A : ControlledPacketTests F b₀ R ι} {X : WindowFrameTrials C near order A}

/-- The selected serving of the datum's earlier request admits its literal
working family. The physical cut moves forward by exactly the reserve.
Source: `04-calculus.tex:42–77,795–869`. -/
theorem WindowFrameServing.admits_atChildCut (D : PacketData Out) (Q : ChildCut m k b)
    (S : WindowFrameServing C mark power
      (Q.working.familyAdmission (Q.reserve) (Q.nonnegative)) X)
    (late : ∀ i, (S.actual.test i).workingAnchor - Q.working.backstep < (X.point i).re)
    (carried : D.carrier.Carries S.actual) :
    let fit := Q.working.refines_familyAdmission (Q.nonnegative)
    let reading := S.atReadingCut (reserve0 := Q.nonnegative) fit late
    Q.Admits D reading.actual ∧ ∀ i,
      (reading.actual.test i).geometry.commonStart = (S.actual.test i).geometry.commonStart + Q.reserve := by
  let fit := Q.working.refines_familyAdmission (Q.nonnegative)
  let reading := S.atReadingCut (reserve0 := Q.nonnegative) fit late
  have working : D.carrier.Carries reading.actual := CarriedFamily.weaken carried fit (fun _ => rfl)
  refine ⟨⟨reading.angular, working, Q.nonnegative, ⟨S.actual, ⟨S.angular, carried⟩, fun _ => rfl⟩⟩, ?_⟩
  intro i
  change (reading.actual.test i).geometry.commonStart = (S.actual.test i).geometry.commonStart + Q.reserve
  rw [(reading.actual.test i).geometry_backstep, (S.actual.test i).geometry_backstep]
  change (S.actual.test i).workingAnchor - Q.working.backstep =
    (S.actual.test i).workingAnchor - (Q.working.backstep + Q.reserve) + Q.reserve
  ring

theorem WindowFrameServing.admits_atReadingCut (D : PacketData Out) (Q : PacketRequest m n k b)
    (S : WindowFrameServing C mark power
      ((D.plan Q).working.familyAdmission (D.familyReserve Q) (D.familyReserve_nonnegative Q)) X)
    (late : ∀ i, (S.actual.test i).workingAnchor - (D.plan Q).working.backstep < (X.point i).re)
    (carried : D.carrier.Carries S.actual) :
    let fit := (D.plan Q).working.refines_familyAdmission (D.familyReserve_nonnegative Q)
    let reading := S.atReadingCut (reserve0 := D.familyReserve_nonnegative Q) fit late
    D.Admits Q reading.actual ∧ ∀ i,
      (reading.actual.test i).geometry.commonStart = (S.actual.test i).geometry.commonStart + D.familyReserve Q :=
  S.admits_atChildCut D (ChildCut.ofDatum D Q) late carried

#print axioms WindowFrameServing.admits_atChildCut
#print axioms WindowFrameServing.admits_atReadingCut

end Hilbert16.CleanRoom
