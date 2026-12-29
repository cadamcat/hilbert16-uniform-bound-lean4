import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.ChartRoomContinuation.PayloadRawCopies
/-! # Local raw germs of polynomial payloads -/

noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Hilbert16.Blueprint Hilbert16.PacketCalculus
open scoped Topology

/-- At one independent input, each raw representative at the first mark
has a representative of the same germ at the second mark.
Source: `04-calculus.tex:90–100,223–241`. -/
def RawGermCopiesAt {Tag : Type} {d : ℕ} (g : LiftedFunction Tag d)
    (oldMark newMark : Tag) (x : ComplexSpace d) : Prop :=
  ∀ r : RepresentativeAt g oldMark x, ∃ q : RepresentativeAt g newMark x,
    g.value r.representative =ᶠ[𝓝 x] g.value q.representative

end Hilbert16.FramePolynomial.ChartRoomAssembly
