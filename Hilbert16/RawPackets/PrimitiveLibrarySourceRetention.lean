import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreePacketData
/-! # Retained path sources on a primitive library's actual packets

The packet selector keeps the source laws for member-dependent later cuts
and rebasing within the original room domains.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77`.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply

variable {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}

/-- Both source laws refer to the datum of each packet actually selected by
this library. Starts for smaller rooms may depend on each member.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77`. -/
def PrimitiveLibrarySourceRetention (L : RetestablePrimitiveLibrary model) : Prop :=
  ∀ (m n k : ℕ) (F : FlagSignature m k) (b : Space n)
    (C : RealFlagCoordinates F n b) (A : PrimitiveFlagMap model C) (word : List (Fin a)),
    let U := (L.packet m n k F b C A word).data.uniform_forward_anchors
    CertifiedFamilyStartRestrictions U ∧ CertifiedFamilyRebaseDomains U

end Hilbert16.RawPackets
