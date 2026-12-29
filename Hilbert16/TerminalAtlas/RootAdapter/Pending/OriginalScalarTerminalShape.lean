import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.FramePolynomial.PayloadCore
/-! # The terminal raw of the constructed scalar

The ordinary terminal polynomial uses its holomorphic ordinary
coefficient at every terminal label. The payload retains that raw,
including its open ordinary representative domain.
Source: `04-calculus.tex:95–109,245–313`, `11-counting.tex:864–894`. -/

noncomputable section

namespace Hilbert16.TerminalAtlas.RootAdapter

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ExponentialMonomial Hilbert16.FramePolynomial Hilbert16.PacketCalculus

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The guarded payload has the ordinary terminal representatives of its
literal polynomial core. -/
theorem terminal_raw_of_framePolyPayloadCore (A : PacketTuple C s) (p : PacketPolynomial s)
    (Z : ItemDomainLists m n b) (sign : Bool) (ν : Space m) :
    let K := framePolyPayloadCore A p Z
    K.raw sign (PacketLabel.leaf m ν) = ordinaryLifted Tag k (K.coefficient sign ν) := by
  change polyOrdinaryTerminalRaw A p sign (PacketLabel.leaf m ν) =
    ordinaryLifted Tag k (polyTerminalCoefficient A p sign ν)
  exact polyOrdinaryTerminalRaw_leaf A p sign ν

end Hilbert16.TerminalAtlas.RootAdapter
