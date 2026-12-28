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

/- For each a split membership in x.support minus {0}, then reduce euler.
The present branch is the literal constant a times x.coef a, followed by its
prefix cast; use constant/product/cast source controls and the given nonnegativity.
The absent branch is the installed zero with factor one. -/
/-- The Euler operator retains the original coefficient source controls. -/
theorem tailSeriesEuler_source_controls (x : TailSeries C D i hi)
    (hx : TailSeriesSourceControls x) :
    TailSeriesSourceControls (TailSeries.euler x) := by
  intro a
  classical
  by_cases ha : a ∈ x.support \ {0}
  · simp only [TailSeries.euler, dite_eq_left ha]
    exact coefTailCast_source_controls (zero_add _) _
      (coefTailProduct_source_controls
        (CoefTail.const C D ⟨i.val + 1, hi⟩ 0 (a : ℂ))
        (x.coef a)
        (zero_nonneg_prefix _)
        (childPrefix_nonneg i (x.nonneg a ha.1))
        (coefTailConst_source_controls C D ⟨i.val + 1, hi⟩ 0 (a : ℂ))
        (hx a))
  · simp only [TailSeries.euler, dite_eq_right ha]
    exact ⟨fun _ => 1, fun _ => zero_lt_one,
      coefTailZero_factorTransport C D ⟨i.val + 1, hi⟩ (childPrefix i a),
      zeroTail_backstep C D ⟨i.val + 1, hi⟩ (childPrefix i a)⟩

end Hilbert16.IndependentDerivatives
