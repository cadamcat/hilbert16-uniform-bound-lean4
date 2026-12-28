import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.AngularControls
import Hilbert16.PackageProofs.HolomorphicProxies.Top.BarrierApproximation
import Hilbert16.PackageProofs.HolomorphicProxies.Top.DefiningExtension
import Hilbert16.PackageProofs.HolomorphicProxies.Top.DerivativeControl
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FamilyAssembly
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandGraphs
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandZeros
import Hilbert16.PackageProofs.HolomorphicProxies.Top.GraphDomain
import Hilbert16.PackageProofs.HolomorphicProxies.Top.InwardCorrections
import Hilbert16.PackageProofs.HolomorphicProxies.Top.InwardRoomWidths
import Hilbert16.PackageProofs.HolomorphicProxies.Top.ProxyComparisonControl
import Hilbert16.PackageProofs.HolomorphicProxies.Top.ReadyCuts
import Hilbert16.PackageProofs.HolomorphicProxies.Top.ReplacementGeometry
import Hilbert16.PackageProofs.HolomorphicProxies.Top.RootClipping
import Hilbert16.PackageProofs.HolomorphicProxies.Top.TailGeometry
import Hilbert16.PackageProofs.HolomorphicProxies.Top.ZeroGapThreshold
/-!
# Holomorphic proxies at the first band with their native narrowed domain

Source: 03-separation.tex:117–120,321–433,1376–1379.
-/

noncomputable section

namespace Hilbert16.PackageProofs.HolomorphicProxies

open Set Filter MeasureTheory Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

theorem separation_holomorphic_proxies_proof (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (S : CoupledSourceEnvelope G)
    (hp : p.val = 0) :
    Nonempty (CoupledProxyFamily G) := by
  exact exists_firstBand_proxy_family G Q hp

end Hilbert16.PackageProofs.HolomorphicProxies
