import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLiteralReference
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # Restriction of the literal analytic reference

The two working cuts are restrictions of one reference path. Their
composition keeps the original reading test.
Source: `03-separation.tex:91–112`, `04-calculus.tex:34–77`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b}
  {ι : Type} {A : ControlledPacketTests F b R ι} {large small : ℝ} {large0 : 0 ≤ large}

def AnalyticLiteralReference.smallerReserve (P : AnalyticLiteralReference A large large0)
    (small0 : 0 ≤ small) (le : small ≤ large) : AnalyticLiteralReference A small small0 := by
  have fit : (R.withBackstep (R.backstep + small) (le_add_of_nonneg_right small0)).Refines
      (R.withBackstep (R.backstep + large) (le_add_of_nonneg_right large0)) :=
    ⟨Set.Subset.rfl, Set.Subset.rfl, Set.Subset.rfl, fun _ h => h, le_rfl, fun _ => le_rfl, fun _ h => h,
      Set.Subset.rfl, le_rfl, le_rfl, add_le_add_right le _, Set.Subset.rfl, Set.Subset.rfl, fun _ h => h⟩
  refine ⟨P.reference.weaken fit rfl,
    ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) P.angular,
    R.refines_familyAdmission small0, P.literal, ?_⟩
  intro i
  exact (P.rules i).mono (sub_le_sub_left (add_le_add_right le _) _)

#print axioms AnalyticLiteralReference.smallerReserve

end Hilbert16.CleanRoom.PositiveAnalytic
