import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeaf
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafIsolation.Top.Normalization
import Hilbert16.Retest.PrefixSupport
/-!
Zero subtrees: the normalization identity of a terminal isolation at a first leaf.
Source: 03-separation.tex:1118–1147,1288–1299.
-/

noncomputable section

namespace Hilbert16.ZeroTargets

open Set Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

theorem terminal_first_leaf_normalization {ν : Retest.FlagExponent m}
    {G : SelectedCoupledPrefix V (packetLastBand C) (exponentCoordinates m ν)}
    {earlier : EarlierTerminalZero G (exponentCoordinates m ν (packetLastBand C))}
    (I : TerminalIsolation G (exponentCoordinates m ν (packetLastBand C))
      (packetLastBand_last C) earlier)
    (win : ∀ sign z, z ∈ terminalCoupledDomain I.narrowing.geometry sign (packetLastBand C) →
      I.next.test.InWindow I.next.coupled.bounds.threshold z.re) :
    ∀ sign z,
      z ∈ coupledInterior I.next.test.geometry sign C.firstBand (packetLastBand C) →
      z ∈ terminalCoupledDomain I.narrowing.geometry sign (packetLastBand C) →
      ∀ (r : RepresentativeAt C.central
        ((I.next.evaluation ()).lift sign C.firstBand) (I.next.test.input z))
        (L : ∀ j, RepresentativeAt (C.logarithm sign C.firstBand j)
          ((I.next.evaluation ()).lift sign C.firstBand) (I.next.test.input z)),
        I.value sign z =
          Complex.exp (∑ j, (exponentCoordinates m ν j : ℂ) * Complex.exp (L j).value) *
            r.value := by
  exact Hilbert16.PackageProofs.FirstLeafIsolation.terminal_first_leaf_normalization I win

end Hilbert16.ZeroTargets
