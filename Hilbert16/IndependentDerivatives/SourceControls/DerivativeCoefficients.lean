import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundCoefficientSeries
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeBackstep
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTail
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTailTransport
import Hilbert16.IndependentDerivatives.SourceControls.SymbolTransport
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.DerivTails
import Hilbert16.OwningSymbols.Pending.BackgroundChildArray
import Hilbert16.OwningSymbols.Pending.FormalDerivativeZero
import Hilbert16.OwningSymbols.SymbolConversion
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Derivatives of literal background coefficients with their source controls

Source: 03-separation.tex:62–76,174–204; 04-calculus.tex:141–158,356–402,403–489.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)

/-- For the derivative of a background child only the indicated slot
of a later symbol contributes a source. The chosen symbols retain their
formulas on longer backward intervals, 03-separation.tex:1380–1392 and
04-calculus.tex:46–77. Each factor is fixed before the
family, for the finite request that contains that coefficient.
Source: 04-calculus.tex:315–354,356–402,407–429. -/
def LaterSlotSources (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k),
      SymbolTail C D q s) : Prop :=
  ∀ q h, ∃ theta : PacketRequest m n k b → ℝ,
    (∀ R, 0 < theta R) ∧ TailFactorTransport (σ q h slot).toPacketTailCore theta ∧
      TailBackstepStable (σ q h slot).toPacketTailCore

end Hilbert16.OwningSymbols

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section

variable (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (hi : i.val + 1 < m) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k),
      SymbolTail C D q s)

/-- Both factors of a mixed derivative are controlled at their actual
occurrences. The background coefficient has factor one, and the later
symbol uses its own selected factor at this slot, 04-calculus.tex:356–402,407–429. -/
theorem derivativeCoefControl (l : Fin m) (a : ℝ)
    (src : LaterSlotSources C D i hi slot σ) :
    DerivativeProductControl (backgroundCoefOf C D i hi l a).tail slot
      (fun q h => (σ q h slot).toSymbol) := by
  choose theta positive transport stable using src
  exact derivativeProductControl_of_origins (backgroundCoefOf C D i hi l a).tail slot
    (fun q h => (σ q h slot).toSymbol) (thetaS := theta)
    (backgroundCoefOf_spec C D i hi l a).2.2.2.2
    (fun q h => symbolTail_factorTransport (σ q h slot) (theta q h) (transport q h))

/-- Differentiate the literal background child along its retained prefix using
exactly the supplied later symbols. Both derivative orders are preserved.
See 04-calculus.tex:351–402,407–429. -/
def derivativeCoefOf (hsource : LaterSlotSources C D i hi slot σ) (l : Fin m) (a : ℝ) :
    CoefTail C D (nextBand i hi) (childPrefix i a) where
  fn := fun sign => liftedIndependentJet ((backgroundCoefOf C D i hi l a).fn sign) [slot]
  tail := derivativeTailCoreOf (backgroundCoefOf C D i hi l a).tail slot
    (fun q h => (σ q h slot).toSymbol) (backgroundCoefOf_spec C D i hi l a).2.1
    (derivativeCoefControl C D i hi slot σ l a hsource)
  keeps := (derivativeTailCoreOf_spec (backgroundCoefOf C D i hi l a).tail slot
    (fun q h => (σ q h slot).toSymbol) (backgroundCoefOf_spec C D i hi l a).2.1
    (derivativeCoefControl C D i hi slot σ l a hsource)).2
      (backgroundCoefOf C D i hi l a).keeps
      (fun q h R hR => (σ q h slot).keeps R (TailRequest.toPrefix hR))

variable (hsource : LaterSlotSources C D i hi slot σ)

/-- The selected later symbols can all be read on the longer interval
of the family's test. Source: 04-calculus.tex:46–77,141–158,356–402. -/
theorem derivativeCoef_backstep (l : Fin m) (a : ℝ) :
    TailBackstepStable (derivativeCoefOf C D i hi slot σ hsource l a).tail :=
  derivativeTail_backstep (backgroundCoefOf C D i hi l a).tail slot
    (fun q h => (σ q h slot).toSymbol) (backgroundCoefOf_spec C D i hi l a).2.1
    (derivativeCoefControl C D i hi slot σ l a hsource)
    (backgroundCoef_backstep C D i hi l a)
    (fun q h => symbolBackstep_of_tail (σ q h slot) (hsource q h).choose_spec.2.2)

/-- The actual derivative coefficient retains the ordinary derivative and
every weighted later-symbol contribution on the original restricted array. -/
theorem derivativeCoefOf_array (l : Fin m) (a : ℝ) (sign : Bool) :
    ((derivativeCoefOf C D i hi slot σ hsource l a).tail.atlas.tree.array sign).toHahnSeries =
      (slotDerivativeArray slot ((backgroundCoefOf C D i hi l a).tail.atlas.tree.array sign)).toHahnSeries +
        ∑ q : Fin m, if h : nextBand i hi ≤ q then
          (exponentWeightArray q ((backgroundCoefOf C D i hi l a).tail.atlas.tree.array sign)).toHahnSeries *
            ((σ q h slot).atlas.tree.array sign).toHahnSeries else 0 :=
  (derivativeTailCoreOf_spec (backgroundCoefOf C D i hi l a).tail slot
    (fun q h => (σ q h slot).toSymbol) (backgroundCoefOf_spec C D i hi l a).2.1
    (derivativeCoefControl C D i hi slot σ l a hsource)).1 sign

/-- A vanishing background array has no derivative contribution. -/
theorem derivativeCoefOf_of_zero (l : Fin m) (a : ℝ)
    (hzero : (backgroundCoefOf C D i hi l a).tail.atlas.tree.array = 0) :
    (derivativeCoefOf C D i hi slot σ hsource l a).tail.atlas.tree.array = 0 :=
  formalDerivative_zero slot (nextBand i hi) _ _
    (fun q h => (σ q h slot).atlas.tree.array)
    (derivativeCoefOf_array C D i hi slot σ hsource l a) hzero

/-- A child absent from both signs contributes no derivative array, including
when the child is retained only to pad the support. -/
theorem derivativeCoefOf_absent (l : Fin m) (a : ℝ)
    (ha : ∀ sign, a ∉ (C.backgroundAtlas l).tree.children sign i 0) :
    (derivativeCoefOf C D i hi slot σ hsource l a).tail.atlas.tree.array = 0 :=
  derivativeCoefOf_of_zero C D i hi slot σ hsource l a
    (backgroundChild_array_zero C l i hi a ha _ (backgroundCoefOf_spec C D i hi l a).2.2.1)

/-- The positive factor is determined by the actual finite derivative requests
before the controlled family. Its full bounds retain the original source
indices and canonical truncations together. -/
theorem derivativeCoefOf_source_controls (l : Fin m) (a : ℝ)
    (theta : ∀ q : Fin m, nextBand i hi ≤ q → PacketRequest m n k b → ℝ)
    (hpositive : ∀ q h R, 0 < theta q h R)
    (hfactor : ∀ q h, TailFactorTransport (σ q h slot).toPacketTailCore (theta q h)) :
    (∀ R, 0 < derivativeSourceMinimum (backgroundCoefOf C D i hi l a).tail slot
      (fun q h => (σ q h slot).toSymbol) (fun _ => 1) theta R / 2) ∧
    SourceTruncatedTailFactorTransport (derivativeCoefOf C D i hi slot σ hsource l a).tail
      (fun R => derivativeSourceMinimum (backgroundCoefOf C D i hi l a).tail slot
        (fun q h => (σ q h slot).toSymbol) (fun _ => 1) theta R / 2) :=
  derivativeTail_source_controls (backgroundCoefOf C D i hi l a).tail slot
    (fun q h => (σ q h slot).toSymbol) (backgroundCoefOf_spec C D i hi l a).2.1
    (fun _ => 1) theta (fun _ => zero_lt_one) hpositive
    (backgroundCoefOf_spec C D i hi l a).2.2.2.2
    (fun q h => symbolTail_factorTransport (σ q h slot) (theta q h) (hfactor q h))

end

end Hilbert16.IndependentDerivatives
