import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedWindowBandSeams
import Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation
import Hilbert16.CleanRoom.Calculus.ScheduledFrameProfile
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.Calculus.WindowLowerOrderCut
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomWeakening
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # The common model of the gap readings

Give each working window the same items, ordinary box and upper jet
orders. The family of this model restricts to the actual working window
on its literal paths and at the same cut. In particular neither the
marked determination nor the physical lead changes.
Source: `03-separation.tex:91–147,191–205`,
`04-calculus.tex:34–77,223–231,494–537,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {R W Z : PacketRequest m n k b}
  {power reserve lead : ℝ} {pos : 0 ≤ reserve} {ι : Type}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}

def profileTest (T : PacketTest F n b Z) (inside : Z.ordinary.larger ⊆ W.ordinary.larger) :
    PacketTest F n b (frameProfile W Z) :=
  { T with full_ordinary_range := fun sign j z mem past =>
      let h := T.full_ordinary_range sign j z mem past
      ⟨h.1, inside h.2⟩ }

def profileFamily (A : ControlledPacketTests F b Z ι) (inside : Z.ordinary.larger ⊆ W.ordinary.larger) :
    ControlledPacketTests F b (frameProfile W Z) ι :=
  { A with test := fun i => profileTest (A.test i) inside }

def gapProfile (template W : PacketRequest m n k b) (B : ℕ) : PacketRequest m n k b :=
  { frameProfile template W with jetOrder := B, taylorOrder := B }

theorem gapProfile_fit {B : ℕ} (jet : W.jetOrder ≤ B) (taylor : W.taylorOrder ≤ B) :
    W.Refines (gapProfile W W B) :=
  ⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl, fun _ => le_rfl, fun _ h => h,
    subset_rfl, jet, taylor, le_rfl, subset_rfl, subset_rfl, fun _ h => h⟩

set_option maxHeartbeats 1600000 in
theorem AngularPreparedWindowReadsLed.atProfile {B : ℕ}
    (read : AngularPreparedWindowReadsLed K C power mark R W reserve pos lead)
    (jet : W.jetOrder ≤ B) (taylor : W.taylorOrder ≤ B) (inside : Z.ordinary.larger ⊆ W.ordinary.larger) :
    AngularPreparedWindowReadsLed K C power mark R (gapProfile Z W B) reserve pos lead := by
  intro ι X A seed hard same angular carried within marks rates
  let T := W.familyAdmission reserve pos
  let Y : ControlledPacketTests F b (gapProfile T T B) ι := profileFamily (W := T) X inside
  let P : ControlledPacketTests F b (gapProfile W W B) ι := profileFamily (W := W) A inside
  have fit : T.Refines (gapProfile T T B) := gapProfile_fit jet taylor
  have fit' := gapProfile_fit jet taylor
  let Y₀ := fullRoomWeakenFamily Y fit Y.commonBound le_rfl
  let A₀ := fullRoomWeakenFamily P fit' P.commonBound le_rfl
  have tests (i) : A₀.test i = (Y₀.test i).weaken (W.refines_familyAdmission pos) := by
    change (profileTest (W := W) (A.test i) inside).weaken fit' = _
    rw [same i]
    rfl
  have rooms : Y.InAngularRooms := angular
  have held : ChartCarries C power Y :=
    ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
  have rooms₀ : Y₀.InAngularRooms :=
    ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) rooms
  have held₀ : ChartCarries C power Y₀ := held.weaken fit (fun _ => rfl)
  have short := W.refines_familyAdmission pos
  have floor : FloorAfterStarts A₀ := by
    intro i u past
    apply within.floor i u
    rw [(A.test i).geometry_backstep]
    exact past
  obtain ⟨c, controls⟩ := ControlledPacketTests.exists_windowControls
    (ControlledPacketTests.InAngularRooms.of_refines short tests rooms₀)
    within.explicit floor within.buffers (held₀.weaken short tests).taylor
  let flags : ∀ i, PacketFlagEvaluation K (A₀.test i) := fun i =>
    PacketFlagEvaluation.onRetainedSubrooms (seed i) rfl
      (fun _ _ _ mem => (P.test i).weaken_domain_subset fit' mem)
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  obtain ⟨M, p, positive, decay, estimates⟩ := read Y₀ A₀ flags tests rooms₀ held₀ controls marks rates
  refine ⟨M, p, positive, decay, fun weight ε hε => ?_⟩
  obtain ⟨far, common, bound⟩ := estimates weight ε hε
  refine ⟨far, common, fun i sign j z clear start ready => ?_⟩
  exact bound i sign j z ⟨clear.past, clear.upward,
    ⟨(P.test i).mem_weaken_domain fit' clear.usable.1 clear.past, clear.usable.2⟩, clear.above⟩ start ready

#print axioms AngularPreparedWindowReadsLed.atProfile

end Hilbert16.CleanRoom
