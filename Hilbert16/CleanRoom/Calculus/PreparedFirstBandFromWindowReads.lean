import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.FarReads
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedRecorded
import Hilbert16.CleanRoom.Calculus.PreparedWindowBandSeams
import Hilbert16.CleanRoom.Calculus.RateFamily
import Hilbert16.CleanRoom.Calculus.RealRays
import Hilbert16.CleanRoom.Calculus.RoomRays
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # The real first-band read of a selected window answer -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {K D : PacketCore Tag F n b} {R W : PacketRequest m n k b}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power reserve lead : ℝ} {reserve0 : 0 ≤ reserve}

/-- The prepared window estimate reads the real first band after the
working cut. The rate family keeps the literal tests and their lifts.
Source: `04-calculus.tex:42–77,95–122,540–605,675–687`. -/
theorem AngularPreparedWindowReadsLed.preparedFirstBand
    (read : AngularPreparedWindowReadsLed K D power mark R W reserve reserve0 lead)
    (lead0 : 0 ≤ lead) :
    PreparedFirstBandReadsAt K D mark power R W reserve reserve0 := by
  intro _
  refine ⟨fun _ _ => lead, fun _ _ => lead0, ?_⟩
  intro ι B
  dsimp only
  intro seed within taylor carries marks
  let reference := W.familyAdmission reserve reserve0
  let fit := W.refines_familyAdmission reserve0
  let cut := B.weaken fit rfl
  let rate := RateFamily.rateFamily cut
  have later (i : ι) : (B.test i).workingAnchor - reference.backstep ≤ (rate.test i).workingAnchor - W.backstep :=
    sub_le_sub_left (le_add_of_nonneg_right reserve0) _
  have angular : rate.InAngularRooms :=
    ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) within.inAngularRooms
  have explicit (i : ι) : ExplicitPath (rate.test i).path ((rate.test i).workingAnchor - W.backstep) :=
    (within.explicit i).mono (later i)
  have floor : FloorAfterStarts rate := fun i u past =>
    within.floor i u (((B.test i).commonStart_le_weakenCut fit).trans_lt past)
  have readTaylor : Nonempty (OrdinaryTaylorControl rate W.taylorOrder) :=
    ordinaryTaylorControl_of_weaken fit (fun _ => rfl) taylor
  obtain ⟨_, window⟩ :=
    ControlledPacketTests.exists_windowControls angular explicit floor within.buffers readTaylor
  obtain ⟨M, _, M0, _, final⟩ := read B rate seed (fun _ => rfl)
    within.inAngularRooms carries window marks (fun _ seen => (rateGapThreshold_shape cut seen).1)
  refine ⟨M, M0, fun weight ε ε0 => ?_⟩
  obtain ⟨far, common, reads⟩ := final weight ε ε0
  refine ⟨far, common, fun i sign t clear after target => ?_⟩
  have ready : ForwardTarget rate far i (t : ℂ) :=
    ⟨target.1, fun _ seen => target.2.1 _ (rateGapThreshold_shape cut seen).2, target.2.2⟩
  have afterReference : (rate.test i).workingAnchor - reference.backstep + lead < t :=
    (add_le_add_left (later i) lead).trans_lt after
  obtain ⟨rep, band, _⟩ := reads i sign D.firstBand (t : ℂ) clear
    (by simpa only [Complex.ofReal_re] using afterReference) ready
  exact ⟨rep, band⟩

#print axioms AngularPreparedWindowReadsLed.preparedFirstBand

namespace JointGrowth.ReserveDraft

variable {T₀ : Type} {n₀ : ℕ} {b₀ : Space n₀} {C₀ : PacketCore T₀ F n₀ b₀}
  {V : ServedChart D} {near : ℕ → Set (ComplexSpace n)}

/-- A prepared chart serves the real rays of each request below the
angle ceiling of its selected order class.
Source: `04-calculus.tex:42–77,199–241,663–694,795–855`. -/
theorem PreparedRoomServices.realRays (service : PreparedRoomServices V near)
    (anchors : PacketRegimeWitness C₀) (bound : ℕ) :
    ∃ cap : Fin m → ℝ, (∀ j, 0 < cap j) ∧ RealNeighbourhood V.chart (near bound) ∧
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
        (∀ j, Q.maximumJoinEpsilon j ≤ cap j) →
        ∃ (jets : ℕ) (gap : ℝ), 0 ≤ gap ∧ RealRaysIn V.chart V.mark V.power Q (near bound) jets gap := by
  obtain ⟨cap, _, cap0, room, slow, serves⟩ := service bound
  refine ⟨cap, cap0, room, fun Q jet taylor angles => ?_⟩
  obtain ⟨_, served⟩ := serves Q jet taylor angles
  obtain ⟨jets, gap, gap0, rays⟩ := roomRays_of_orders room served.startsWith slow V.room anchors
  refine ⟨jets, gap, gap0, ?_⟩
  intro n₁ b₁ R₁ ι A jet₁ taylor₁ shorter explicit O box compact nearBox roomBox range flat
  obtain ⟨far, common, S, starts⟩ :=
    rays A jet₁ taylor₁ shorter explicit O box compact nearBox roomBox range flat
  exact ⟨far, common, S.toRealRays, S.chartCarries fun i => (explicit i).rulesTo, starts⟩

#print axioms PreparedRoomServices.realRays

end JointGrowth.ReserveDraft

end Hilbert16.CleanRoom
