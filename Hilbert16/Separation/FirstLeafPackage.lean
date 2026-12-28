import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.Pending.FirstLeafRoot
import Hilbert16.ZeroTargets.Pending.FirstLeafChain
/-!
The first-leaf chain from its first-band prefix on the selected path, the
finite child isolations, the terminal isolation and its normalization.
Source: 03-separation.tex:1065–1116,1211–1299.
-/

open Hilbert16.Separation Hilbert16.ZeroTargets

namespace Hilbert16.Blueprint.Packages

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Couple the first band on the selected path, then isolate each coordinate of the
first paired leaf in turn and finally its terminal ordinary coefficient.
Source: 03-separation.tex:1065–1116,1211–1299. -/
theorem separation_first_leaf_isolation_proof (C : PacketCore Tag F n b) (D : PacketData C)
    (V : PacketPathSupply C D) (ν : Retest.FlagExponent m)
    (first : FirstPairedExponent C ν) (h : V.History)
    (no_joins : (V.state h).request.retainedJoins = ∅) :
    Nonempty (FirstLeafIsolation V ν h) := by
  obtain ⟨G₀, hext, hpath, hanchor, hlifts⟩ := exists_first_leaf_root V ν h no_joins
  exact firstLeafIsolation_of_root D V ν first h G₀ hext hpath hanchor hlifts

end Hilbert16.Blueprint.Packages
