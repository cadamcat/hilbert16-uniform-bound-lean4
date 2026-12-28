import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Items
import Hilbert16.OrdinaryPacketPackages.Coordinate.Values
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateItemListsNhds
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateItemListsOpen
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateTransitionListsBudget
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateTreeFacts
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateValueFacts
import Hilbert16.Retest.FormalArray
/-!
# The ordinary coordinate leaf core

The coordinate leaf of a real packet field `P` keeps every original raw
representative with its lift and admitted domain, replacing only the value by
the coordinate on zero prefixes and zero elsewhere; its central function is the
coordinate on the original central representatives. The flag, rooms, lifts,
backgrounds, logarithms, background atlases and cutoffs are those of `P`. Item by item, the core
lists the base domains of `P` that its preparation uses (Coordinate/Items.lean).
Source: 03-separation.tex:91–98; 04-calculus.tex:95–158,210–285,623–652.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The coordinate raw at a label, on the original representatives. -/
def coordinateRaw (P : RealPacketField Tag F n b) (j : Fin n) (sign : Bool)
    (α : PacketLabel m) : LiftedFunction Tag (n + k) where
  Representative := (P.core.raw sign α).Representative
  tag := (P.core.raw sign α).tag
  domain := (P.core.raw sign α).domain
  domain_open := (P.core.raw sign α).domain_open
  value := fun _ => coordinateValue k j α
  smooth := fun _ => ((coordinateValueFacts m n k j).value_smooth α _).of_le le_top
  overlap := fun _ _ _ _ _ => rfl

/-- The coordinate central function, on the original central representatives. -/
def coordinateCentral (P : RealPacketField Tag F n b) (j : Fin n) :
    LiftedFunction Tag (n + k) where
  Representative := P.core.central.Representative
  tag := P.core.central.tag
  domain := P.core.central.domain
  domain_open := P.core.central.domain_open
  value := fun _ x => x (Fin.castAdd k j)
  smooth := fun _ => ((coordinateValueFacts m n k j).coordinate_smooth _).of_le le_top
  overlap := fun _ _ _ _ _ => rfl

/-- The raw atlas of the coordinate leaf. -/
def coordinateAtlas (P : RealPacketField Tag F n b) (j : Fin n) : PacketAtlas Tag F n b where
  tree := coordinateTree b j (coordinateTreeFacts m n b j)
  raw := coordinateRaw P j
  raw_independent := fun _ α _ x y _ _ hord _ =>
    (coordinateValueFacts m n k j).value_independent α x y hord
  central := coordinateCentral P j
  central_holomorphic := fun _ => (coordinateValueFacts m n k j).coordinate_analytic _
  root_coverage := fun sign r x hx =>
    (P.core.root_coverage sign r x hx).map fun s => ⟨s.representative, s.contains, s.same_lift⟩
  root_identity := fun _ _ x _ _ => (coordinateValueFacts m n k j).root_value x
  coefficient := coordinateCoefficient b j (coordinateTreeFacts m n b j)
  terminal_identity := fun _ ν _ x _ _ => (coordinateValueFacts m n k j).leaf_value ν x
  absent_raw := fun _ i α a ha _ x _ => (coordinateValueFacts m n k j).child_value i α a ha x

/-- The ordinary coordinate leaf core of `P`: the coordinate atlas on the flag,
rooms, lifts, backgrounds, logarithms, background atlases and cutoffs of `P`, and, item by item,
the base domains of `P` that the coordinate preparation uses through the items it keeps or adds
(`coordinateTransitionLists`, `coordinateLabelLists`, `coordinateUseLists`).
Source: 03-separation.tex:91–98; 04-calculus.tex:95–158,210–285,623–652. -/
def coordinateCore (P : RealPacketField Tag F n b) (j : Fin n) : PacketCore Tag F n b :=
  { P.core with
    toPacketAtlas := coordinateAtlas P j
    realCentral := fun x hx =>
      ⟨(P.core.realCentral x hx).representative, (P.core.realCentral x hx).contains,
        (P.core.realCentral x hx).same_lift⟩
    realRawRoot := fun sign x hx =>
      (P.core.realRawRoot sign x hx).map fun r => ⟨r.representative, r.contains, r.same_lift⟩
    realFunction := fun x => (x (Fin.castAdd k j) : ℂ)
    realFunction_analytic := fun x _ =>
      (coordinateValueFacts m n k j).real_analytic x (Set.mem_univ x)
    realFunction_identity := fun _ _ => rfl
    transitionDomains := coordinateTransitionLists P.core
    labelDomains := coordinateLabelLists P.core
    useDomains := coordinateUseLists P.core
    transitionDomains_nhds := (coordinateItemLists_nhds P.core).1
    labelDomains_nhds := (coordinateItemLists_nhds P.core).2.1
    useDomains_nhds := (coordinateItemLists_nhds P.core).2.2
    transitionDomains_open := (coordinateItemLists_open P.core).1
    labelDomains_open := (coordinateItemLists_open P.core).2.1
    useDomains_open := (coordinateItemLists_open P.core).2.2
    transitionDomains_budget := coordinateTransitionLists_budget P.core }

end Hilbert16.OrdinaryPacketPackages
