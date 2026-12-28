import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundCoefficientSeries
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficientSeries
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.SymbolBandInputs
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
/-! # Source controls on the installed background and derivative series

Source: 03-separation.tex:62–76,174–204; 04-calculus.tex:141–158,356–402,403–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Every coefficient of the installed background series retains its actual
sources with factor one, including the zero coefficients outside its support.
The factor precedes every request and controlled family. -/
theorem backgroundSeries_factorTransport (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (hi : i.val + 1 < m) (l : Fin m) (a : ℝ) :
    TailFactorTransport ((backgroundSeries C D i hi l).coef a).tail (fun _ => 1) :=
  backgroundSeriesOf_factorTransport C D i hi l a

/-- The installed derivative series uses the supplied later symbols on the
original background support and the zero tail elsewhere. Each actual
coefficient has a positive factor fixed before the family, and one full
bound retains both source factors with its canonical truncations. -/
theorem derivativeSeries_source_controls (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (hi : i.val + 1 < m) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k),
      SymbolTail C D q s)
    (hsource : LaterSlotSources C D i hi slot σ) (l : Fin m) (a : ℝ)
    (theta : ∀ q : Fin m, nextBand i hi ≤ q → PacketRequest m n k b → ℝ)
    (hpositive : ∀ q h R, 0 < theta q h R)
    (hfactor : ∀ q h, TailFactorTransport (σ q h slot).toPacketTailCore (theta q h)) :
    ∃ factor : PacketRequest m n k b → ℝ,
      (∀ R, 0 < factor R) ∧
      SourceTruncatedTailFactorTransport ((derivativeSeries C D i hi slot σ hsource l).coef a).tail
        factor :=
  derivativeSeriesOf_source_controls C D i hi slot σ hsource l a theta hpositive hfactor

end Hilbert16.IndependentDerivatives
