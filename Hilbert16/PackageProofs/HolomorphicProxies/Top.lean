import Hilbert16.PackageProofs.HolomorphicProxies.Top.FamilyAssembly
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
