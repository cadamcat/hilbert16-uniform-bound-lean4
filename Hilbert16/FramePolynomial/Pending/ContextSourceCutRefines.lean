import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.PacketCalculus.CanonicalRoom
set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus
  Hilbert16.OrdinaryPacketPackages
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- The cut changes only ordinary. Project the two intersections to the
original smaller and larger boxes; every item and numerical control is rfl.
Use these inclusions as the last room fields of Refines.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
/-- The concrete finite-domain cut refines its input request. -/
theorem frameContextSourceRequest_refines (C : PacketCore Tag F n b)
    (R : PacketRequest m n k b) :
    R.Refines (frameContextSourceRequest C R) := by
  exact ⟨Subset.rfl, Subset.rfl, Subset.rfl, fun _ h => h, le_rfl,
    fun _ => le_rfl, fun _ h => h, Subset.rfl, le_rfl, le_rfl, le_rfl,
    inter_subset_left, inter_subset_left, fun _ h => h⟩

end Hilbert16.FramePolynomial
