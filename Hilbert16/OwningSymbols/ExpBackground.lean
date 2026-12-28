import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.ExponentialTailProduction
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Tails
/-!
# Tails of the background exponentials

The exponential `e^{b_{l,p}}` of a current background is a tail at band `p` with the
zero prefix, by descending induction on the band: on the last band its expansion has ordinary
leaf coefficients, and on an earlier band `e^{b_{l,p}} = e^{b_{l,p+1}} exp(b_{l,p} - b_{l,p+1})`
with the increment of strictly positive order. Source: 04-calculus.tex:141–158,315–354.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The exponential of a current background is a tail at every band after the first.
Source: 04-calculus.tex:315–354. -/
theorem expBackgroundTail_exists (C : PacketCore Tag F n b) (D : PacketData C) (p : Fin m)
    (hp : 0 < p.val) (l : Fin m) :
    ∃ T : PacketTailCore C D p 0 (fun sign => liftedExp (C.background sign p l)),
      T.KeepsOrders := by
  obtain ⟨T, orders, _⟩ :=
    IndependentDerivatives.expBackgroundTail_with_source_controls C D p hp l
  exact ⟨T, orders⟩

end Hilbert16.OwningSymbols
