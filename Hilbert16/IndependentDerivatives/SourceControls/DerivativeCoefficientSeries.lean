import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundCoefficientSeries
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTailTransport
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.IndependentDerivatives.SourceControls.ZeroTailTransport
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.SymbolConversion
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
/-! # Background derivative series with certified actual coefficients

Source: 03-separation.tex:62–76,174–204; 04-calculus.tex:141–158,356–402,403–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section

variable (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (hi : i.val + 1 < m) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k),
      SymbolTail C D q s)
    (hsource : LaterSlotSources C D i hi slot σ)

open Classical in
/-- Use the original background support, literal derivative coefficients on
the support, and the literal zero coefficient elsewhere. -/
def derivativeSeriesOf (hsource : LaterSlotSources C D i hi slot σ) (l : Fin m) : TailSeries C D i hi where
  support := (backgroundSeriesOf C D i hi l).support
  left_finite := (backgroundSeriesOf C D i hi l).left_finite
  nonneg := (backgroundSeriesOf C D i hi l).nonneg
  coef := fun a => if a ∈ (backgroundSeriesOf C D i hi l).support then
      derivativeCoefOf C D i hi slot σ hsource l a
    else zeroCoefOf C D _ _
  absent_value := by
    intro a ha sign r x hx
    revert r
    rw [if_neg ha]
    intro r _
    rfl
  absent_array := by
    intro a ha
    rw [if_neg ha]
    exact (zeroCoefOf_spec C D _ _).1

/-- Each actual series coefficient has a positive early factor and one full
source-bearing bound witness. The absent branch supplies factor one itself. -/
theorem derivativeSeriesOf_source_controls (l : Fin m) (a : ℝ)
    (theta : ∀ q : Fin m, nextBand i hi ≤ q → PacketRequest m n k b → ℝ)
    (hpositive : ∀ q h R, 0 < theta q h R)
    (hfactor : ∀ q h, TailFactorTransport (σ q h slot).toPacketTailCore (theta q h)) :
    ∃ factor : PacketRequest m n k b → ℝ,
      (∀ R, 0 < factor R) ∧
      SourceTruncatedTailFactorTransport ((derivativeSeriesOf C D i hi slot σ hsource l).coef a).tail
        factor := by
  classical
  change ∃ factor, (∀ R, 0 < factor R) ∧ SourceTruncatedTailFactorTransport
    (if a ∈ (backgroundSeriesOf C D i hi l).support then
      derivativeCoefOf C D i hi slot σ hsource l a else zeroCoefOf C D _ _).tail factor
  by_cases ha : a ∈ (backgroundSeriesOf C D i hi l).support
  · rw [if_pos ha]
    exact ⟨_, derivativeCoefOf_source_controls C D i hi slot σ hsource l a theta hpositive hfactor⟩
  · rw [if_neg ha]
    exact ⟨fun _ => 1, fun _ => zero_lt_one, (zeroCoefOf_spec C D _ _).2.2⟩

end

end Hilbert16.IndependentDerivatives
