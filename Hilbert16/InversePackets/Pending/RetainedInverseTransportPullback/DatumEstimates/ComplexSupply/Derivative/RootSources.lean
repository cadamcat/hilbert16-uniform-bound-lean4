import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.PacketCalculus.LiftedDerivatives
/-! # The retained raw root of an independent derivative

Source: 04-calculus.tex:356–402,494–500.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

/-- At the root the derivative retains every source representative and its
whole domain, before any evaluation or test is chosen. -/
def DerivativeRootSources (K : DerivativeConstruction C S slot) : Prop :=
  ∀ sign, K.core.raw sign (PacketLabel.root m) =
    liftedIndependentJet (C.raw sign (PacketLabel.root m)) [slot]

end Hilbert16.InversePackets.DatumEstimates
