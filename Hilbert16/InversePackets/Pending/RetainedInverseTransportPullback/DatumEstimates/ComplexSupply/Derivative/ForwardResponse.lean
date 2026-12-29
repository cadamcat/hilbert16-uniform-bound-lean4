import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.Pending.DerivPlannedEstimates
/-! # Derivative responses with their full source evaluations

The derivative response is evaluated from the selected response of the
original datum. The full original tests and evaluations are retained before
the forward evaluation is applied.
Source: 03-separation.tex:78–112; 04-calculus.tex:95–127,223–241,356–402.
-/

set_option maxHeartbeats 1600000
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

/-- The source-cutoff certificate of the concrete derivative producer. -/
def DerivativeCutoffSources (K : DerivativeConstruction C S slot) : Prop :=
  ∀ R O h A E c, (K.evaluationMap.evaluateOn R O h A E).cutoffDomain c =
      E.cutoffDomain (cast K.cutoffType c) ∧
    ((K.evaluationMap.evaluateOn R O h A E).cutoff c).lift =
      (E.cutoff (cast K.cutoffType c)).lift

end Hilbert16.InversePackets.DatumEstimates
