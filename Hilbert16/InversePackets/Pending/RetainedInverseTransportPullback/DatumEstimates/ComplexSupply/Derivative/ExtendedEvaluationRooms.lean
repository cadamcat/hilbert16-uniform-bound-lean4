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
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.ForwardRooms
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.SaturatedEvaluation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Source admission compatible with representative-domain extensions

The full admitted source evaluation is retained. The derivative evaluation
keeps its source's band and terminal determinations, while raw domains and
cutoff determinations may be chosen from actual local representatives.
Source: 04-calculus.tex:93–109,223–241.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

/-- The full forward evaluation also retains the source's terminal tags. -/
theorem derivativeForward_terminalLift (K : DerivativeConstruction C S slot)
    {R O : PacketRequest m n k b} (h : (K.evaluationMap.prepare R).Refines O)
    {T : PacketTest F n b O} (E : PacketEvaluation C T) :
    (K.evaluationMap.evaluateOverlay h E).terminalLift = E.terminalLift :=
  K.evaluationMap.evaluateOn_terminalLift R O h T E

/-- Admission retains an actual admitted full source at the paying request,
with the same complete tests and band/terminal determinations. Its response
clause uses the original selected response, without an additional hypothesis.
The selected evaluation preserves coverage at the original seed points,
03-separation.tex:91–147 and 04-calculus.tex:95–109,356–402. -/
def derivativeForwardData_extendedEvaluationRooms (D : PacketData C)
    (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn) (hcut : DerivativeCutoffSources K) (V : RoomComplexPathSupply C D) :
    DatumEvaluationRooms K.core (derivativeForwardData D K reads hcover hcut) where
  accepts R ι A E :=
    ∃ (sourceA : ControlledPacketTests F b (D.plan (derivBaseRequest D K R)).working ι)
      (sourceE : ∀ i, PacketEvaluation C (sourceA.test i)),
      V.evaluations.accepts (derivBaseRequest D K R) ι sourceA sourceE ∧
      A = sourceA.weaken (PacketRequest.overlay_refines_right
        ((K.evaluationMap.refines _).trans (derivativeForward_refines D K R))) rfl ∧
      (∀ i, (E i).lift = (sourceE i).lift) ∧
      ∀ i, (E i).terminalLift = (sourceE i).terminalLift

/-- Extending representative domains preserves source admission. The actual
full source, its tests and all its admitted data are kept literally.
The selected evaluation preserves coverage at the original seed points,
03-separation.tex:91–147 and 04-calculus.tex:95–109,356–402. -/
theorem derivativeForwardData_extendedEvaluationRooms_saturate (D : PacketData C)
    (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn) (hcut : DerivativeCutoffSources K)
    (V : RoomComplexPathSupply C D)
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b ((derivativeForwardData D K reads hcover hcut).plan R).working ι)
    (E : ∀ i, PacketEvaluation K.core (A.test i))
    (h : (derivativeForwardData_extendedEvaluationRooms D K reads hcover hcut V).accepts R ι A E)
    (cutoffTags : ι → K.core.Cutoff → Tag) :
    (derivativeForwardData_extendedEvaluationRooms D K reads hcover hcut V).accepts R ι A
      (fun i => derivativeSaturatedEvaluation (E i) (cutoffTags i)) := by
  obtain ⟨sourceA, sourceE, hsource, hfamily, hlifts, hterminal⟩ := h
  exact ⟨sourceA, sourceE, hsource, hfamily, hlifts, hterminal⟩

end Hilbert16.InversePackets.DatumEstimates
