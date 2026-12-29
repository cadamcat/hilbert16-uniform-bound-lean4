import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.SourceIntersection
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.SourceResponseBounds
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.RawSaturation
/-! # Admission retaining every cutoff source

Source: 04-calculus.tex:93–109,223–241,356–402.
-/

noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

/-- The full forward evaluation retains the actual source cutoff domains
and determinations under its request weakening. -/
theorem derivativeForward_cutoff_source (K : DerivativeConstruction C S slot)
    (hcut : DerivativeCutoffSources K)
    {R O : PacketRequest m n k b} (h : (K.evaluationMap.prepare R).Refines O)
    {T : PacketTest F n b O} (E : PacketEvaluation C T) (c : K.core.Cutoff) :
    (K.evaluationMap.evaluateOverlay h E).cutoffDomain c =
        E.cutoffDomain (cast K.cutoffType c) ∧
      ((K.evaluationMap.evaluateOverlay h E).cutoff c).lift =
        (E.cutoff (cast K.cutoffType c)).lift :=
  hcut R _ h T E c

end Hilbert16.InversePackets.DatumEstimates
