import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.DerivativeTransport.Overlay
import Hilbert16.RequestRooms.AngularRooms
/-! # Admission under the base reading of an overlay -/

noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Reading an overlay at its base request commutes with the literal cut of
the earlier reference. Source: `04-calculus.tex:36–58,356–402`. -/
theorem datumOverlayFamily_admitted {S W : PacketRequest m n k b}
    {ι : Type} {carrier : FamilyCarrier C} {A : ControlledPacketTests F b (S.overlay W) ι}
    {reserve : ℝ} (admission : FamilyAdmittedAt carrier A reserve) :
    FamilyAdmittedAt carrier (datumOverlayFamily A) reserve := by
  obtain ⟨angular, carried, nonnegative, ⟨early⟩⟩ := admission
  refine ⟨angular.elim (fun p h => ⟨p, h.1, fun i => h.2 i⟩),
    ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩, nonnegative, ⟨?_⟩⟩
  let reference : ControlledPacketTests F b (W.familyAdmission reserve nonnegative) ι :=
    datumOverlayFamily (S' := S) early.reference
  refine ⟨reference, ?_, ?_⟩
  · obtain ⟨angular, carried⟩ := early.admitted
    exact ⟨angular.elim (fun p h => ⟨p, h.1, fun i => h.2 i⟩),
      ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩⟩
  · intro i
    exact congrArg (datumOverlayTest (S' := S) (Q' := W)) (early.reads i)

#print axioms datumOverlayFamily_admitted

end Hilbert16.InversePackets.DatumEstimates
