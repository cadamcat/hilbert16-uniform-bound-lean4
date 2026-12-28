import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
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

/- Unfold the two predicates. Classical choice on the existing supplier for
each real coefficient yields theta a and its two properties. Choose this
function before R and before all family arguments; no finite/uniform lower
bound over all real coefficients is asserted. -/
/-- One coefficient-indexed factor function is chosen before any family, as
required to feed the same series coefficients into the band assembler. -/
theorem tailSeriesSourceFactors_exists (x : TailSeries C D i hi)
    (hx : TailSeriesSourceControls x) :
    ∃ theta : ℝ → PacketRequest m n k b → ℝ,
      (∀ a R, 0 < theta a R) ∧
      (∀ a, TailFactorTransport (x.coef a).tail (theta a)) := by
  refine ⟨fun a => Classical.choose (hx a), ?_, ?_⟩
  · intro a R
    exact (Classical.choose_spec (hx a)).1 R
  · intro a
    exact (Classical.choose_spec (hx a)).2.1

end Hilbert16.IndependentDerivatives
