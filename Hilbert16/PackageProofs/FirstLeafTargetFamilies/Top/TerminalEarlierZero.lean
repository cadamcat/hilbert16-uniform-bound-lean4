import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# The earlier ordinary germs at a selected first leaf

Changing the last coordinate to an earlier child strictly lowers the paired
exponent. Both ordinary coefficient germs therefore vanish.
Source: 03-separation.tex:1065–1092,1118–1122,1288–1299.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- The terminal earlier-zero input belongs to every actual selected last node. -/
theorem leaf_first_terminal_earlier_zero (ν : Hilbert16.Retest.FlagExponent m)
    (first : FirstPairedExponent C ν)
    (G : SelectedCoupledPrefix D.pathSupply (packetLastBand C) (exponentCoordinates m ν)) :
    EarlierTerminalZero G (exponentCoordinates m ν (packetLastBand C)) := by
  intro c hc sign
  have before : ∀ i : Fin m, i < packetLastBand C →
      (Function.update (exponentCoordinates m ν) (packetLastBand C) c) i =
        exponentCoordinates m ν i := by
    intro i hi
    exact Function.update_of_ne (ne_of_lt hi) _ _
  have strict : (Function.update (exponentCoordinates m ν) (packetLastBand C) c)
      (packetLastBand C) < exponentCoordinates m ν (packetLastBand C) := by
    simpa only [Function.update_self] using (Set.mem_Iio.mp hc.2)
  have earlier := exponentOfCoordinates_lt_of_first_difference
    (Function.update (exponentCoordinates m ν) (packetLastBand C) c)
    (exponentCoordinates m ν) (packetLastBand C) before strict
  rw [exponentOfCoordinates_coordinates] at earlier
  exact first.2 sign _ earlier

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
