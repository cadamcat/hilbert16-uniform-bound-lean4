import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.ElementaryBackstep
import Hilbert16.IndependentDerivatives.SourceControls.InstalledSeriesTransport
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.SymbolBandInputs
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
/-! # Source controls for the original symbol-band series

Source: 03-separation.tex:174–204; 04-calculus.tex:315–354,356–402,407–452.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Choose each actual input symbol's factor function from hsource, before
any family. Apply derivativeSeries_source_controls to each coefficient a with
those same functions and their choose_spec proofs. Project the ordinary source
conjunct from the same full bound, retaining the supplied sigma and its slot. -/
/-- The original derivative series retains sources from the same supplied later
symbols, with a positive factor for each actual coefficient and request.
See 04-calculus.tex:351–402,407–429. -/
theorem derivativeSeries_from_source_controls
    (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)
    (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k),
      SymbolTail C D q s)
    (hsource : LaterSlotSources C D i hi slot σ)
    (l : Fin m) :
    TailSeriesSourceControls (derivativeSeries C D i hi slot σ hsource l) := by
  unfold TailSeriesSourceControls
  let theta : ∀ (q : Fin m) (h : nextBand i hi ≤ q), PacketRequest m n k b → ℝ :=
    fun q h => (hsource q h).choose
  have hpositive :
      ∀ (q : Fin m) (h : nextBand i hi ≤ q) (R : PacketRequest m n k b),
        0 < theta q h R := by
    intro q h R
    exact (hsource q h).choose_spec.1 R
  have hfactor :
      ∀ (q : Fin m) (h : nextBand i hi ≤ q),
        TailFactorTransport (σ q h slot).toPacketTailCore (theta q h) := by
    intro q h
    exact (hsource q h).choose_spec.2.1
  intro a
  unfold CoefTailSourceControls
  obtain ⟨factor, hpos, hTB⟩ :=
    derivativeSeries_source_controls C D i hi slot σ hsource l a theta hpositive hfactor
  have stable : TailBackstepStable ((derivativeSeries C D i hi slot σ hsource l).coef a).tail := by
    classical
    let property := fun x : CoefTail C D (nextBand i hi) (childPrefix i a) =>
      TailBackstepStable x.tail
    change property (if a ∈ (backgroundSeries C D i hi l).support then
        derivativeCoef C D i hi slot σ hsource l a
      else CoefTail.zero C D (nextBand i hi) (childPrefix i a))
    split
    · exact derivativeCoef_backstep C D i hi slot σ hsource l a
    · exact zeroTail_backstep C D (nextBand i hi) (childPrefix i a)
  refine ⟨factor, hpos, ?_, stable⟩
  intro R hR hG W hW ι A E B K hK hside
  obtain ⟨TB, hOut, _⟩ := hTB R hR hG W hW ι A E B K hK hside
  exact ⟨TB, hOut⟩

end Hilbert16.IndependentDerivatives
