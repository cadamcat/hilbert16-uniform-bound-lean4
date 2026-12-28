import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.PayloadRawCopies
import Hilbert16.FramePolynomial.PayloadCore
/-! # Local raw germs of polynomial payloads -/

set_option autoImplicit false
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

/-- The arithmetic of raw polynomial payloads preserves local agreement
between two marks. The hypothesis only concerns the operand germs at the
given independent input. Source: `04-calculus.tex:223–241,245–313`. -/
def FramePolyPayloadPreservesRawGerms : Prop :=
  ∀ {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s)
    (Z : ItemDomainLists m n b) (oldMark newMark : Tag) (x : ComplexSpace (n + k))
    (copies : ∀ i sign α, RawGermCopiesAt ((A.core i).raw sign α) oldMark newMark x),
    ∀ sign α, RawGermCopiesAt ((framePolyPayloadCore A p Z).raw sign α) oldMark newMark x

end Hilbert16.FramePolynomial.ChartRoomAssembly
