import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeaf
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafIsolation.Top.Root
import Hilbert16.Retest.PrefixSupport
/-!
# The first-band prefix of a first-leaf chain

On a selected history without retained joins, a later request on the same path
carries the first-band coupling of the first paired leaf.
Source: 03-separation.tex:1211–1224,1288–1299,1335–1354.
-/

noncomputable section

namespace Hilbert16.Separation

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

theorem exists_first_leaf_root (V : PacketPathSupply C D) (ν : Retest.FlagExponent m)
    (h : V.History) (no_joins : (V.state h).request.retainedJoins = ∅) :
    ∃ G₀ : SelectedCoupledPrefix V C.firstBand (exponentCoordinates m ν),
      LaterRequestExtension (V.state h).request G₀.request ∧
      SamePacketPath ((V.state h).family.test ()) G₀.test ∧
      ((V.state h).family.test ()).workingAnchor ≤ G₀.test.workingAnchor ∧
      (G₀.evaluation ()).lift = ((V.state h).evaluation ()).lift :=
  Hilbert16.PackageProofs.FirstLeafIsolation.exists_first_leaf_root V ν h no_joins

end Hilbert16.Separation
