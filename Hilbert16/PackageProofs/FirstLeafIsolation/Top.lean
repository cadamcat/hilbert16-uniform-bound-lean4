import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafIsolation.Top.Chain
import Hilbert16.PackageProofs.FirstLeafIsolation.Top.EarlierChildren
import Hilbert16.PackageProofs.FirstLeafIsolation.Top.Root
import Hilbert16.Retest.PrefixSupport
/-!
# Finite isolation of the first paired exponent

Pass the finite earlier siblings at each selected coordinate and retain
all earlier seams, then isolate the terminal ordinary coefficient.
Source: 03-separation.tex:1065–1116,1211–1299.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FirstLeafIsolation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem separation_first_leaf_isolation_proof (C : PacketCore Tag F n b) (D : PacketData C)
    (V : PacketPathSupply C D) (ν : Retest.FlagExponent m)
    (first : FirstPairedExponent C ν) (h : V.History)
    (no_joins : (V.state h).request.retainedJoins = ∅) :
    Nonempty (FirstLeafIsolation V ν h) := by
  obtain ⟨G₀, extension, path, anchor, lifts⟩ := exists_first_leaf_root V ν h no_joins
  exact firstLeafIsolation_of_root D V ν first h G₀ extension path anchor lifts
    (fun p hp G => first_leaf_earlier_children first p hp G)

end Hilbert16.PackageProofs.FirstLeafIsolation
