import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.SaturatedEvaluation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.SourceIntersection
/-! # Raw representative extensions with fixed cutoffs

Source: 04-calculus.tex:93–109,223–241.
-/

noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- Extend the raw and background raw representative domains, keeping the
entire cutoff evaluations and their original domains. -/
def derivativeRawSaturatedEvaluation (E : PacketEvaluation C T) : PacketEvaluation C T :=
  { derivativeSaturatedEvaluation E (fun c => (E.cutoff c).lift) with
    cutoffDomain := E.cutoffDomain
    cutoff := E.cutoff }

/-- Every atom retains its determination, including each fixed cutoff. -/
theorem derivativeRawSaturatedEvaluation_atom_lift (E : PacketEvaluation C T)
    (a : PacketAtom C) :
    (a.evaluation (derivativeRawSaturatedEvaluation E)).lift = (a.evaluation E).lift := by
  cases a <;> rfl

variable {Q : PacketCore Tag F n b} {W O : PacketRequest m n k b}
  {A : PacketTest F n b O}

/-- Retain the actual source domains after extending only raw representatives. -/
def derivativeSourceRawSaturation (h : W.Refines O) (source : PacketEvaluation C A)
    (E : PacketEvaluation Q (A.weaken h)) : PacketEvaluation Q (A.weaken h) :=
  derivativeSourceIntersection h source (derivativeRawSaturatedEvaluation E)

end Hilbert16.InversePackets.DatumEstimates
