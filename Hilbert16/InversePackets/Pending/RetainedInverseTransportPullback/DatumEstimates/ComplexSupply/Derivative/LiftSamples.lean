import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.CutoffAdmission
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.CutoffSamples
/-! # Every atom sample on a derivative interpolant

Source: 04-calculus.tex:93–109,223–241,356–402.
-/

noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Filter Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

/-- Evaluate the original interpolant through the derivative map, extend
only raw representative domains, and retain its full source domains. -/
def derivativeLiftEvaluation (K : DerivativeConstruction C S slot)
    {R O : PacketRequest m n k b} (h : (K.evaluationMap.prepare R).Refines O)
    {T : PacketTest F n b O} (source : PacketEvaluation C T) :
    PacketEvaluation K.core
      (T.weaken (PacketRequest.overlay_refines_right ((K.evaluationMap.refines R).trans h))) :=
  derivativeSourceRawSaturation
    (PacketRequest.overlay_refines_right ((K.evaluationMap.refines R).trans h)) source
    (K.evaluationMap.evaluateOverlay h source)

/-- All atom determinations of the extended derivative evaluation remain
those of their original sources, including terminal and cutoff tags. -/
theorem derivativeLiftEvaluation_atom_lift (K : DerivativeConstruction C S slot)
    (hcut : DerivativeCutoffSources K)
    {R O : PacketRequest m n k b} (h : (K.evaluationMap.prepare R).Refines O)
    {T : PacketTest F n b O} (source : PacketEvaluation C T) (a : PacketAtom K.core) :
    (a.evaluation (derivativeLiftEvaluation K h source)).lift =
      ((derivativeSourceAtom K a).evaluation source).lift := by
  let hO := PacketRequest.overlay_refines_right ((K.evaluationMap.refines R).trans h)
  exact (derivativeSourceIntersection_atom_lift hO source
    (derivativeRawSaturatedEvaluation (K.evaluationMap.evaluateOverlay h source)) a).trans
    ((derivativeRawSaturatedEvaluation_atom_lift (K.evaluationMap.evaluateOverlay h source) a).trans
      (derivativeSourceAtom_lift K hO source (K.evaluationMap.evaluateOverlay h source)
        (K.evaluationMap.evaluateOverlay_lift h source)
        (derivativeForward_terminalLift K h source)
        (fun c => (derivativeForward_cutoff_source K hcut h source c).2) a))

end Hilbert16.InversePackets.DatumEstimates
