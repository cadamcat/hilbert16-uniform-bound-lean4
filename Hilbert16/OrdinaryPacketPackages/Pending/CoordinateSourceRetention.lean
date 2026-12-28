import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.OrdinaryPacketPackages.Coordinate.Data
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateRebaseDomainTransport
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateStartRestrictionTransport
/-! # Source retention in the ordinary coordinate datum

The installed coordinate production is the fitted-room transport of its
parent production. Its certified cuts and rebases therefore keep the same
source histories, thresholds, lifts and same-index angular domains.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,93–158.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Both source laws hold for the production installed in the literal
coordinate datum. Each later request retains its original room-fit and
full-domain ordinary-range conditions.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,93–158. -/
theorem coordinateData_sourceRetention
    (P : RealPacketField Tag F n b) (j : Fin n)
    (cuts : CertifiedFamilyStartRestrictions P.data.uniform_forward_anchors)
    (domains : CertifiedFamilyRebaseDomains P.data.uniform_forward_anchors) :
    CertifiedFamilyStartRestrictions (coordinateData P j).uniform_forward_anchors ∧
      CertifiedFamilyRebaseDomains (coordinateData P j).uniform_forward_anchors :=
  ⟨coordinateTransportProduction_startRestrictions P j cuts,
    coordinateTransportProduction_rebaseDomains P j domains⟩

end Hilbert16.OrdinaryPacketPackages
