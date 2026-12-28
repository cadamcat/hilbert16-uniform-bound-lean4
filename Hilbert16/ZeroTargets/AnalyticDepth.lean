import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.CoupledGrowthPropagation
import Hilbert16.Separation.FinalProxyFamily
import Hilbert16.Separation.HolomorphicProxiesPackage
import Hilbert16.Separation.NonfinalProxyFamily
/-
Zero subtrees: holomorphic proxies and propagated growth at every depth.

Mathematical names only. The general-depth proxy and growth statements of
the coupled analytic chain, assembled from the constructions of the
separation library: at the final retained index the explicit final proxy
model, at the first band the holomorphic first-band side construction, and
otherwise the nonfinal side construction; growth is the raw propagated bound
through the isolated inner joins together with its proxy-domain version.
Source: 03-separation.tex:321–433 (proxies), 435–500 (growth), 1376–1394.
-/
namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- Holomorphic proxies at every coupling depth: the final retained index by
the explicit final model, the first band by holomorphic first-band rates, and
a nonfinal positive depth by the nonfinal side construction.
Source: 03-separation.tex:321–433,1376–1379. -/
theorem coupled_holomorphic_proxies_proof (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (S : CoupledSourceEnvelope G) :
    Nonempty (CoupledProxyFamily G) := by
  by_cases hlast : p.val + 1 = m
  · exact Separation.exists_final_coupled_proxy_family G Q hlast
  · have hnonfinal : p.val + 1 < m := by have := p.isLt; omega
    by_cases hp : p.val = 0
    · exact Separation.exists_firstBand_nonfinal_coupled_proxy_family G Q hp hnonfinal
    · exact Separation.exists_nonfinal_coupled_proxy_family G Q S hnonfinal
        (Nat.pos_of_ne_zero hp)

/-- Propagated growth at every coupling depth: the raw coupled bound through
the isolated inner joins, and its version on the proxy domain with the proxy
side and safe-column improvements.
Source: 03-separation.tex:435–500,1376–1394. -/
theorem coupled_growth_propagation_proof (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) :
    Nonempty (CoupledGrowth G) ∧ Nonempty (CoupledProxyGrowth G B) := by
  obtain ⟨raw⟩ := Separation.exists_coupled_raw_growth G Q
  exact ⟨⟨raw⟩, Separation.exists_coupled_proxy_growth G Q B raw⟩

end Hilbert16.Blueprint

#print axioms Hilbert16.Blueprint.coupled_holomorphic_proxies_proof
#print axioms Hilbert16.Blueprint.coupled_growth_propagation_proof
