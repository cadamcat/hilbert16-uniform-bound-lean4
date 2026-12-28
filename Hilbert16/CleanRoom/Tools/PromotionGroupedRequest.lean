import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.PromotionGroupedSelectedLayout
import Hilbert16.CleanRoom.Tools.ScalingRegrouping
/-! # The lift of a regrouped completed chart

The lift reads the independent coordinates and actual input maps.
Writing the completed scalings as their power-one thicknesses
therefore preserves all the geometric and numerical request data.
Source: `05-elimination.tex:233–269,383–401,838–858`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D : Endpoint source} {C : Segment Y J D} {L : Layout C e r}

/-- Carry the request through the alternative representation of the
same completed operations. -/
def asThickness (R : LiftRequest X I L) : LiftRequest X I L.asThickness where
  center := R.center
  augmented := R.augmented
  retention := R.retention
  clock := R.clock
  starts := R.starts
  aligned := R.aligned
  lower_inputs := R.lower_inputs
  transverse_input := R.transverse_input
  free_inputs := R.free_inputs
  lower_slots := R.lower_slots
  mode := R.mode
  width := R.width
  prescribed := R.prescribed
  regular := R.regular
  unit_moderate := R.unit_moderate
  promotion_slot := R.promotion_slot
  sensitivity := R.sensitivity

#print axioms asThickness

end Hilbert16.CleanRoom.LiftRequest
