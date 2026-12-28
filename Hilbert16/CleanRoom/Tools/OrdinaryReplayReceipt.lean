import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CommonSelection
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FinalSelection
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.OrdinaryJetsValue
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.TrackedRegime
/-! # The ordinary input receipt of a completed thickness replay -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r}

/-- The actual finite replay at the stage before the last inverse
correction. The ordinary variation comparison already holds here.
The correction is a continuation of this same history. A bound
tested at the earlier stage can therefore be transported through
the correction as a positive operand. -/
def OrdinaryReplayReceipt (R : LiftRequest X I L) (V : Segment X I E)
    (accuracy : ℕ) : Prop :=
  ∃ (U : Endpoint source) (W : Segment X I U) (O : Endpoint source)
    (tail : U.Earlier E) (p : CommonInputs D U R.mode.fresh)
    (proj : CommonInputs J I 1) (time : ℕ → ℕ) (pw : ℕ),
      W.retention = R.retention ∧ V.retention = R.retention ∧
      W.InitialReadings ∧ R.openingEquation W.earlier time ∧
      (∀ j, (proj.ordinary j).val = j.val) ∧
      (∃ s, Tracks D.anchors.point D.b (p.project ∘ U.anchors.point) s) ∧
      (∀ᶠ i in atTop, p.project (U.anchors.point i) ∈ D.field.core.realDomain) ∧
      R.ordinaryInputs W.earlier C.earlier p proj accuracy ∧
      R.finalSelection W V O R.ambientReferenceTransverse pw

end Hilbert16.CleanRoom.LiftRequest
