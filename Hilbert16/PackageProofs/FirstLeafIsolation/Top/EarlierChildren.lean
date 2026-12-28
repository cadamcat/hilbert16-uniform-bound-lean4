import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafIsolation.Top.ChildUpgrade
import Hilbert16.PackageProofs.FirstLeafIsolation.Top.EarlierFold
import Hilbert16.Retest.PrefixSupport
/-!
# Passing the finitely many siblings before the first paired exponent

Every earlier child has zero terminal subtree. Process the finite child
set in increasing order, retaining the actual raw upgrade of each child.
Source: 03-separation.tex:1065–1116,1243–1256,1288–1299.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FirstLeafIsolation

open Set Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

noncomputable def first_leaf_earlier_children {ν : Retest.FlagExponent m}
    (first : FirstPairedExponent C ν) (p : Fin m) (hp : p.val + 1 < m)
    (G : SelectedCoupledPrefix V p (exponentCoordinates m ν)) :
    EarlierChildrenUpgraded G (exponentCoordinates m ν p) := by
  classical
  apply earlierUpgrades_of_step
  intro c hc below
  have belowC : EarlierChildrenUpgraded G c := by
    intro c' hc'
    apply below c'
    · exact ⟨hc'.1, Set.mem_Iio.mpr
        (lt_trans (Set.mem_Iio.mp hc'.2) (Set.mem_Iio.mp hc.2))⟩
    · exact Set.mem_Iio.mp hc'.2
  exact (zero_child_upgrade (hp := hp) belowC
    (firstPaired_earlier_child first p c (Set.mem_Iio.mp hc.2))).some

end Hilbert16.PackageProofs.FirstLeafIsolation
