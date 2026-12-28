import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.AlgebraSourceTransport
import Hilbert16.IndependentDerivatives.SourceControls.ArithmeticBackstep
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
/-! # Source controls through finite band-series operations

Source: 03-separation.tex:174–204; 04-calculus.tex:245–313,356–402,403–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}

/- For each a unpack both input suppliers. Choose the minimum of their
factors at summandRequest of the two actual coefficient atlases. Positivity
is lt_min; the full same-bound supplier is coefTailAdd_factorTransport. -/
/-- Addition retains an early positive factor for each actual sum coefficient. -/
theorem tailSeriesAdd_source_controls (x y : TailSeries C D i hi)
    (hx : TailSeriesSourceControls x) (hy : TailSeriesSourceControls y) :
    TailSeriesSourceControls (TailSeries.add x y) := by
  intro a
  rcases hx a with ⟨thetax, hthetax_pos, hthetax_trans, bx⟩
  rcases hy a with ⟨thetay, hthetay_pos, hthetay_trans, byStable⟩
  refine ⟨fun R => min (thetax (summandRequest (x.coef a).tail.atlas (y.coef a).tail.atlas R))
      (thetay (summandRequest (x.coef a).tail.atlas (y.coef a).tail.atlas R)),
    fun R => lt_min (hthetax_pos _) (hthetay_pos _),
    coefTailAdd_factorTransport (x.coef a) (y.coef a) thetax thetay hthetax_trans hthetay_trans,
    sumTail_backstep _ _ bx byStable⟩

end Hilbert16.IndependentDerivatives

