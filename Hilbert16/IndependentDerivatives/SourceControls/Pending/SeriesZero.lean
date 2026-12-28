import Hilbert16.Blueprint.FlagGeometry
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
/-! # Source controls through finite band-series operations

Source: 03-separation.tex:174–204; 04-calculus.tex:245–313,356–402,403–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}

/- For each coefficient choose the constant function one, use zero_lt_one and
coefTailZero_factorTransport. TailSeries.zero.coef is that installed zero. -/
/-- Every coefficient of the actual zero series supplies factor one. -/
theorem tailSeriesZero_source_controls (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (hi : i.val + 1 < m) :
    TailSeriesSourceControls (TailSeries.zero C D i hi) := by
  intro a
  exact ⟨fun _ => 1, fun _ => zero_lt_one, coefTailZero_factorTransport C D ⟨i.val + 1, hi⟩ (childPrefix i a),
      zeroTail_backstep C D ⟨i.val + 1, hi⟩ (childPrefix i a)⟩

end Hilbert16.IndependentDerivatives
