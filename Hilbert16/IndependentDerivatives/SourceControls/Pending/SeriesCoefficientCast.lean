import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.OwningSymbols.TailAlgebra
/-! # Source controls through finite band-series operations

Source: 03-separation.tex:174–204; 04-calculus.tex:245–313,356–402,403–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}

/- Substitute the prefix equality; then the actual coefficient and every full
bound, request, source and positive factor are unchanged. -/
/-- Casting the prefix preserves the same coefficient source supplier. -/
theorem coefTailCast_source_controls {p : Fin m} {π π' : Space p.val}
    (h : π = π') (x : CoefTail C D p π) (hx : CoefTailSourceControls x) :
    CoefTailSourceControls (x.cast h) := by
  subst h
  exact hx

end Hilbert16.IndependentDerivatives
