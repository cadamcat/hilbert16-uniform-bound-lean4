import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BiasCorrections
import Hilbert16.Separation.FinalProxyFamily
import Hilbert16.Separation.FirstBandBarrierDerivative
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.Pending.NonfinalProxyAssembly
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RootNarrowing
/-!
Holomorphic proxies at the first band on a common narrowed full coupled
domain: corrected later rates, their lifted logarithms and positive proxy
sides inside the old room. If the first band is the final retained index the
family is the explicit final model of `FinalProxyFamily`; otherwise the
first-band rates are holomorphic and the side construction of
`NonfinalProxyAssembly` applies.
Source: §3, lines 117–120, 321–433 and 1376–1379.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- At the first band, when it is not the final retained index, the corrected
later rates and lifted logarithms, with positive proxy sides of the full
barrier `Z_p - w ∑_{l>p} Z_l - Z_p / L_p^σ`, form a holomorphic proxy family.
Source: 03-separation.tex:117–120, 321–433, 1376–1379. -/
theorem exists_firstBand_nonfinal_coupled_proxy_family (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : p.val = 0)
    (hnonfinal : p.val + 1 < m) : Nonempty (CoupledProxyFamily G) := by
  obtain ⟨base, error, rawError, bias, cutFloor, D, hfloor, hD, hQ, hnumeric,
      hbiasAnalytic, hbiasLimit, hbiasSmall, hcorrection⟩ :=
    exists_inward_coupled_corrections_with_outer_band_control G Q
  obtain ⟨derivativeFar, M, hM, hbase, hvertical⟩ :=
    exists_firstBand_inwardBiasedCoupledBarrier_vertical_deriv_control G Q hp hnonfinal
      base bias cutFloor hfloor hbiasAnalytic hbiasLimit hbiasSmall
  exact exists_coupled_proxy_family_of_vertical_barrier_deriv G Q base error rawError
    bias cutFloor D M hfloor hD hM hQ hnumeric hcorrection derivativeFar hbase hvertical

end Hilbert16.Separation

namespace Hilbert16.Blueprint.Packages

open Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- Holomorphic proxies exist for every first-band coupled family: at the
final retained index by the explicit final model, and otherwise by the
side construction for holomorphic first-band rates. -/
theorem separation_holomorphic_proxies_proof (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (_S : CoupledSourceEnvelope G)
    (hp : p.val = 0) :
    Nonempty (CoupledProxyFamily G) := by
  by_cases hlast : p.val + 1 = m
  · exact exists_final_coupled_proxy_family G Q hlast
  · exact exists_firstBand_nonfinal_coupled_proxy_family G Q hp (by have := p.isLt; omega)

end Hilbert16.Blueprint.Packages

#print axioms Hilbert16.Blueprint.Packages.separation_holomorphic_proxies_proof
