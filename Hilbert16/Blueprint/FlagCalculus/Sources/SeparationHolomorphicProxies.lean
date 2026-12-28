import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top

/-!
# `separation_holomorphic_proxies`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Sources`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter MeasureTheory
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

namespace Packages

/-- At the first band, correct the actual later rates, preserve their lifted
logarithms, and place positive holomorphic-proxy sides inside the old room.
Full forward backstep coverage uses the explicit eligible-anchor condition.
The first-band data are holomorphic across the real ray and have no
antiholomorphic sources (03-separation.tex:117–120).
Source: 03-separation.tex:321–433,1376–1379. -/
theorem separation_holomorphic_proxies (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (S : CoupledSourceEnvelope G)
    (hp : p.val = 0) :
    Nonempty (CoupledProxyFamily G) :=
  Hilbert16.PackageProofs.HolomorphicProxies.separation_holomorphic_proxies_proof G Q S hp
