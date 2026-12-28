import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.ElementaryBackstep
import Hilbert16.IndependentDerivatives.SourceControls.InstalledSumTransport
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesCoefficientCast
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesCoefficientConstant
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesCoefficientProduct
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
/-! # Source controls for coefficient operations in band series

Source: 03-separation.tex:174–204; 04-calculus.tex:245–313,356–402,403–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}

/- For each a split membership in x.support and reduce TailSeries.scale.
On support apply coefTailProduct_source_controls to the actual constant and
x.coef a with the existing nonnegative prefixes, then coefTailCast_source_controls.
Off support use factor one with coefTailZero_factorTransport. -/
/-- Scaling the actual series retains each coefficient's source supplier. -/
theorem tailSeriesScale_source_controls (c : ℂ) (x : TailSeries C D i hi)
    (hx : TailSeriesSourceControls x) :
    TailSeriesSourceControls (TailSeries.scale c x) := by
  intro a
  classical
  by_cases ha : a ∈ x.support
  · simp only [TailSeries.scale, dite_eq_left ha]
    exact coefTailCast_source_controls (zero_add _) _
      (coefTailProduct_source_controls
        (CoefTail.const C D ⟨i.val + 1, hi⟩ 0 c) (x.coef a)
        (zero_nonneg_prefix _) (childPrefix_nonneg i (x.nonneg a ha))
        (coefTailConst_source_controls C D ⟨i.val + 1, hi⟩ 0 c)
        (hx a))
  · simp only [TailSeries.scale, dite_eq_right ha]
    exact ⟨fun _ => 1, fun _ => zero_lt_one,
      coefTailZero_factorTransport C D ⟨i.val + 1, hi⟩ (childPrefix i a),
      zeroTail_backstep C D ⟨i.val + 1, hi⟩ (childPrefix i a)⟩

end Hilbert16.IndependentDerivatives
