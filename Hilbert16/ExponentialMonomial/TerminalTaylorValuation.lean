import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.TaylorTree
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.Retest.FormalArray
/-! # A common valuation of terminal Taylor terms -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

/-- Evaluate every terminal factor at the same ordinary point, using the
original background-atlas coefficients. The scale entries are unused by
full-length terms and are set to zero.
Source: 04-calculus.tex:141–158,337–346. -/
def terminalTermValuation {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (C : PacketCore Tag F n b) (sign : Bool)
    (z : ComplexSpace n) : TermValuation m m where
  factor f := ((C.backgroundAtlas f.1).coefficient sign f.2).value z
  background l := ((C.backgroundAtlas l).coefficient sign 0).value z
  scale _ := 0

end Hilbert16.ExponentialMonomial
