import Hilbert16.Blueprint.FlagCalculus.InterpolationTests
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.RealImplicitPathFamily
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealSubrooms
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagChartFrame
/-!
# Controls for the angular rooms

Reading a family of a refinement at the earlier request restricts the rooms to the earlier
request's forward range. The common angles stay below the earlier ceilings. A family whose members use different join angles
is not in the angular rooms of any request, and no member of an angular family has a join angle
above the request's ceiling. The admission of trial rooms is asked of the families that the old
chart's construction accepts, so it demands neither a test outside every controlled family nor a
test without the ordinary Taylor control at the request's Taylor order.
Source: `03-separation.tex:36–43,91–99,115–147,191–204,1358`; `04-calculus.tex:34–52,223–231,291–304`;
`02-flags.tex:581–617`.
-/

noncomputable section

namespace Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b}

/-- Restricting a test of a refinement to the forward range of the earlier request
preserves the angular parameters.
Source: `03-separation.tex:91–99,142–147`; `04-calculus.tex:223–231,291–304`. -/
theorem PacketTest.InAngularRoomsAt.weaken {Q : PacketRequest m n k b} {T : PacketTest F n b Q}
    {p : AngularParameters m} (h : T.InAngularRoomsAt p) (hR : R.Refines Q) :
    (T.weaken hR).InAngularRoomsAt p := by
  obtain ⟨joins, side, upper, buffer, lower⟩ := h
  have starts (sign : Bool) (j : Fin m) :
      (T.geometry.room sign j).start ≤ T.workingAnchor - R.backstep :=
    (T.geometry.common_start sign j).trans_le (T.commonStart_le_weakenCut hR)
  exact ⟨joins, side, fun s j u hu => upper s j u ((starts s j).trans_lt hu), buffer,
    fun s j hj u hu => lower s j hj u ((starts s j).trans_lt hu)⟩

/-- The memberwise restriction of an angular family of a refinement to the earlier
request is an angular family of that request.
Source: `03-separation.tex:91–99,142–147,191–204`; `04-calculus.tex:223–231,291–304`. -/
theorem ControlledPacketTests.InAngularRooms.of_refines {Q : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b Q ι} {B : ControlledPacketTests F b R ι} (hR : R.Refines Q)
    (tests : ∀ i, B.test i = (A.test i).weaken hR) (hA : A.InAngularRooms) :
    B.InAngularRooms := by
  obtain ⟨p, large, inside⟩ := hA
  refine ⟨p, hR.2.2.2.2.1.trans large, fun i => ?_⟩
  rw [tests i]
  exact (inside i).weaken hR

end Hilbert16.Blueprint
