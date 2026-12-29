import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.ForwardResponse
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.ForwardRooms
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.SaturatedEvaluation
/-! # Source admission compatible with representative-domain extensions

The full admitted source evaluation is retained. The derivative evaluation
keeps its source's band and terminal determinations, while raw domains and
cutoff determinations may be chosen from actual local representatives.
Source: 04-calculus.tex:93–109,223–241.
-/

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

end Hilbert16.InversePackets.DatumEstimates
