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
# `separation_coupled_growth`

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

/-- At the first band, the raw growth bound is the coupled one, with the
side and safe-column improvements, on the original and on the proxy domain.
Source: 03-separation.tex:149–172,435–500,1376–1394. -/
theorem separation_coupled_growth (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (hp : p.val = 0) :
    Nonempty (CoupledGrowth G) ∧ Nonempty (CoupledProxyGrowth G B) :=
  Hilbert16.PackageProofs.CoupledGrowth.separation_coupled_growth_proof G Q B hp
