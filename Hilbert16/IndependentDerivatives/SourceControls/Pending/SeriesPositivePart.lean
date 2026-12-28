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
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
/-! # Source controls through finite band-series operations

Source: 03-separation.tex:174–204; 04-calculus.tex:245–313,356–402,403–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}

/- For each a split a=0 and reduce TailSeries.posPart.coef. At zero use
factor one with coefTailZero_factorTransport; elsewhere reuse hx a exactly. -/
/-- Removing the zero child preserves all actual positive-part source suppliers. -/
theorem tailSeriesPositivePart_source_controls (x : TailSeries C D i hi)
    (hx : TailSeriesSourceControls x) :
    TailSeriesSourceControls (TailSeries.posPart x) := by
  intro a
  classical
  by_cases ha : a = 0
  · simp only [TailSeries.posPart, ite_eq_left ha]
    exact ⟨fun _ => 1, fun _ => zero_lt_one,
      coefTailZero_factorTransport C D ⟨i.val + 1, hi⟩ (childPrefix i a),
      zeroTail_backstep C D ⟨i.val + 1, hi⟩ (childPrefix i a)⟩
  · simp only [TailSeries.posPart, ite_eq_right ha]
    exact hx a

end Hilbert16.IndependentDerivatives
