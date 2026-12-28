import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesCoefficientSum
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
/-! # Source controls for coefficient operations in band series

Source: 03-separation.tex:174–204; 04-calculus.tex:245–313,356–402,403–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}

/- For each fixed a the literal locSum coefficient is a finite CoefTail.sum
of (s n).coef a, over the original range floor(a/delta)+1. Apply
coefTailFiniteSum_source_controls and extract each mapped term's supplier
from hsource n a. No minimum over all n or a is asserted. -/
/-- The original locally finite coefficient sum retains source controls. -/
theorem tailSeriesLocSum_source_controls (s : ℕ → TailSeries C D i hi)
    (δ : ℝ) (hδ : 0 < δ) (hs : ∀ n, ∀ a ∈ (s n).support, n * δ ≤ a)
    (hsource : ∀ n, TailSeriesSourceControls (s n)) :
    TailSeriesSourceControls (TailSeries.locSum s δ hδ hs) := by
  intro a
  apply coefTailFiniteSum_source_controls
  intro x hx
  obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx
  exact hsource n a

end Hilbert16.IndependentDerivatives
