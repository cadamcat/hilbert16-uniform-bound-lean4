import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.DataPlan
import Hilbert16.IndependentDerivatives.Pending.DerivPlannedEstimates
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.ForwardData
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.ForwardResponse
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The rooms and source evaluations of canonical derivative data

Source: 03-separation.tex:78–112; 04-calculus.tex:46–52,95–127,223–241,356–402.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

/-- A derivative test read at its paying request, retaining all its fields. -/
def derivativeForwardBaseTest {W Q : PacketRequest m n k b}
    (T : PacketTest F n b (W.overlay Q)) : PacketTest F n b Q where
  path := T.path
  ordinary := T.ordinary
  workingAnchor := T.workingAnchor
  working_anchor_after_tuning := T.working_anchor_after_tuning
  geometry := T.geometry
  geometry_order := T.geometry_order
  side_weight_guard := T.side_weight_guard
  join_epsilon_guard := T.join_epsilon_guard
  full_ordinary_range := T.full_ordinary_range
  backstep_room := T.backstep_room
  path_backstep := T.path_backstep
  geometry_backstep := T.geometry_backstep

/-- The derivative data ask exactly the original rooms under the test map,
including the original total real reference and ordinary domain.
The selected evaluation preserves coverage at the original seed points,
03-separation.tex:91–147 and 04-calculus.tex:95–109,356–402. -/
theorem derivativeForwardData_room_transport (D : PacketData C)
    (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn)
    (hcut : DerivativeCutoffSources K) :
    DatumRoomTransport D (derivativeForwardData D K reads hcover hcut) := by
  refine ⟨derivBaseRequest D K,
    (fun _ T => derivativeForwardBaseTest T),
    (fun R _ A => derivPlannedBaseFamily D K R A), ?_⟩
  intro R
  refine ⟨PacketRequest.overlay_controls _ _, (fun _ h => h), ?_, ?_⟩
  · intro T
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  · intro ι A
    exact ⟨fun _ => rfl, Iff.rfl⟩

/-- The same family of base tests supplies the room condition.
Source: `04-calculus.tex:46–77,223–241`.
The selected evaluation preserves coverage at the original seed points,
03-separation.tex:91–147 and 04-calculus.tex:95–109,356–402. -/
def derivativeForwardData_testwise (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn) (hcut : DerivativeCutoffSources K) (V : RoomComplexPathSupply C D) :
    SupplyRooms K.core (derivativeForwardData D K reads hcover hcut) where
  holds R ι tests := V.rooms.holds (derivBaseRequest D K R) ι
    (fun i => derivativeForwardBaseTest (tests i))
  family_of R ι A h := V.rooms.family_of _ ι (derivPlannedBaseFamily D K R A) h
  selected_angular R ι A admission E :=
    V.rooms.selected_angular (derivBaseRequest D K R) ι (derivPlannedBaseFamily D K R A)
      (derivPlannedBaseAdmission D K R admission) (derivPlannedBaseEvaluation D K R A E)

/-- Admit precisely forward evaluations with an admitted full source. The
response clause uses the actual selected original response, so it applies
without an extra source-admission hypothesis at the datum's caller.
The selected evaluation preserves coverage at the original seed points,
03-separation.tex:91–147 and 04-calculus.tex:95–109,356–402. -/
def derivativeForwardData_evaluationRooms (D : PacketData C)
    (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn)
    (hcut : DerivativeCutoffSources K) (V : RoomComplexPathSupply C D) :
    DatumEvaluationRooms K.core (derivativeForwardData D K reads hcover hcut) where
  accepts R ι A E :=
    ∃ (sourceA : ControlledPacketTests F b (D.plan (derivBaseRequest D K R)).working ι)
      (sourceE : ∀ i, PacketEvaluation C (sourceA.test i)),
      V.evaluations.accepts (derivBaseRequest D K R) ι sourceA sourceE ∧
      A = sourceA.weaken (PacketRequest.overlay_refines_right
        ((K.evaluationMap.refines _).trans (derivativeForward_refines D K R))) rfl ∧
      HEq E (fun i => K.evaluationMap.evaluateOverlay (derivativeForward_refines D K R)
        (sourceE i))

end Hilbert16.InversePackets.DatumEstimates
