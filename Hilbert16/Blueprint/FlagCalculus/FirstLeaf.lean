import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafIsolation.Top
import Hilbert16.Retest.PrefixSupport
noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

namespace Packages

/-- Pass the finite earlier siblings at each of the finitely many selected
coordinates, using their deeper zero-subtree upgrades, and then isolate the
terminal ordinary coefficient. Keep old inner seams and factored later
normalizations at each step. Individual constants and return times may grow
along this finite construction; no common family estimate is asserted here.
Source: 03-separation.tex:1065–1116,1211–1299. -/
theorem separation_first_leaf_isolation (C : PacketCore Tag F n b) (D : PacketData C)
    (V : PacketPathSupply C D) (ν : Retest.FlagExponent m)
    (first : FirstPairedExponent C ν) (h : V.History)
    (no_joins : (V.state h).request.retainedJoins = ∅) :
    Nonempty (FirstLeafIsolation V ν h) :=
  Hilbert16.PackageProofs.FirstLeafIsolation.separation_first_leaf_isolation_proof
    C D V ν first h no_joins

end Packages

/-- The last selected prefix has exactly the next terminal-comparison input;
its ordinary earlier children are zero germs, rather than deleted packets. -/
theorem first_leaf_terminal_input {ν : Retest.FlagExponent m} {h : V.History}
    (I : FirstLeafIsolation V ν h) :
    Nonempty (TerminalIsolation (I.node (packetLastBand C))
      (exponentCoordinates m ν (packetLastBand C))
        (packetLastBand_last C) I.terminal_earlier) := ⟨I.terminal⟩

#print axioms exponentOfCoordinates_lt_of_first_difference
#print axioms firstPaired_earlier_subtrees
#print axioms firstPaired_earlier_child
#print axioms packetLastBand_last
#print axioms Packages.separation_first_leaf_isolation
#print axioms first_leaf_terminal_input

end Hilbert16.Blueprint
