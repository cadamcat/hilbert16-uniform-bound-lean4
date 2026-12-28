import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top.ProxyClosure
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
/-!
# Initial coupled growth on the original and proxy domains

At the first band, the actual raw value supplies the coupled growth and
its side and safe-column improvements on both retained domains.
Source: 03-separation.tex:149–172,435–500,1376–1394.
-/

noncomputable section

namespace Hilbert16.PackageProofs.CoupledGrowth

open Set Filter MeasureTheory Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

theorem separation_coupled_growth_proof (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (hp : p.val = 0) :
    Nonempty (CoupledGrowth G) ∧ Nonempty (CoupledProxyGrowth G B) := by
  exact ⟨⟨rootCoupledGrowth Q hp⟩, root_proxy_growth Q B hp⟩

end Hilbert16.PackageProofs.CoupledGrowth
