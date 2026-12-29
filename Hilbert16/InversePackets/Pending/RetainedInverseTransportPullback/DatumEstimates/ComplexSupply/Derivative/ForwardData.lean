import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.IndependentDerivatives.DerivHistories
import Hilbert16.IndependentDerivatives.Data
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.ForwardResponse
/-! # Full derivative data with the literal source response installed

Source: 03-separation.tex:78–112; 04-calculus.tex:34–77,95–127,223–241,356–402.
-/

noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

/-- Select differentiated bounds on the actual forward evaluation. -/
def derivativeForwardBounds (K : DerivativeConstruction C S slot) :
    DerivBoundsSelection K :=
  fun ι R O hPO A E κ B hG hside =>
    Classical.choose (K.source_bounds ι R O hPO A E κ B hG hside)

/-- The selected bounds have both exact truncations and the output controls. -/
theorem derivativeForwardBounds_spec (K : DerivativeConstruction C S slot) :
    DerivBoundsSelectionSpec K (derivativeForwardBounds K) := by
  intro ι R O hPO A E κ B hG hside
  exact Classical.choose_spec (K.source_bounds ι R O hPO A E κ B hG hside)

end Hilbert16.InversePackets.DatumEstimates
