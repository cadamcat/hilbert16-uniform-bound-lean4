import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.ForwardRooms
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneData
/-! # Literal source rooms and admission on monotone plans

Source: 03-separation.tex:78–112; 04-calculus.tex:46–77,95–127,223–241,245–313,356–402.
-/

noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

/-- The same family of base tests supplies the room condition.
Source: `04-calculus.tex:46–77,223–241`.
The selected evaluation preserves coverage at the original seed points,
03-separation.tex:91–147 and 04-calculus.tex:95–109,356–402. -/
def derivativeMonotoneData_testwise (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn)    (hcut : DerivativeCutoffSources K)    (V : RoomComplexPathSupply C D) : SupplyRooms K.core (derivativeMonotoneData D K reads hcover hcut) where
  holds R ι tests := V.rooms.holds (derivativeMonotoneBaseRequest D K R) ι
    (fun i => derivativeForwardBaseTest (tests i))
  family_of R ι A h := V.rooms.family_of _ ι (derivativeMonotoneBaseFamily D K R A) h
  selected_angular R ι A admission E :=
    V.rooms.selected_angular (derivativeMonotoneBaseRequest D K R) ι
      (derivativeMonotoneBaseFamily D K R A) (polyTestsRetype_admitted D.carrier admission)
      (derivativeMonotoneBaseEvaluation D K R A E)

end Hilbert16.InversePackets.DatumEstimates
