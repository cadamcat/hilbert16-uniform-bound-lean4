import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLiteralReference
import Hilbert16.CleanRoom.Calculus.ScheduledDeletedFringe
import Hilbert16.CleanRoom.Calculus.ScheduledLiteralReserve
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # The literal reference of a child estimate

Weaken the longer family to the working cut and retain its
real equations. For the covering trials use only the requested
part of the reserve, independently of any extra admission.
Source: `03-separation.tex:91–112`, `04-calculus.tex:46–77,795–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route.ChildReference

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates PositiveAnalytic

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {K : PacketCore Tag F n b} {V : ServedChart K}
  {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
  {lead : ℝ}

theorem literal (h : ChildReference V A lead) (nonneg : 0 ≤ lead) :
    A.InAngularRooms ∧ ChartCarries V.chart V.power A ∧
      Nonempty (AnalyticLiteralReference A lead nonneg) := by
  obtain ⟨reserve, pos, enough, B, same, angular, held⟩ := h
  have fit := W.refines_familyAdmission pos
  let P : AnalyticLiteralReference A reserve pos := ⟨B, angular, fit, same, held.tuned⟩
  exact ⟨ControlledPacketTests.InAngularRooms.of_refines fit same angular,
    held.weaken fit same, ⟨P.smallerReserve nonneg enough⟩⟩

#print axioms literal

end Hilbert16.CleanRoom.Route.ChildReference
