import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.CorrectedNarrowings
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandBias
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandFunctions
/-!
# The full first-band family of holomorphic proxies

The corrected native narrowings retain the original packet values and
rates, compatible lifted logarithms, whole-closure estimates, and the
requested forward real rays.
Source: 03-separation.tex:117–120,321–433,1376–1379.
-/

noncomputable section

namespace Hilbert16.PackageProofs.HolomorphicProxies

open Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The original first-band controlled family has native holomorphic
proxies with all side, closure, and eligible-anchor clauses. -/
theorem exists_firstBand_proxy_family (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : p.val = 0) : Nonempty (CoupledProxyFamily G) := by
  classical
  obtain ⟨far, bias, error, comparison, hcomparison, hmembers⟩ :=
    exists_firstBand_corrected_narrowings G Q hp
  choose N hopen hready hforward hweight hpower hclosure hfunctions hdefining
    hpositive hfringe hcomparisons using hmembers
  refine ⟨{
    far := far
    narrowing := N
    domain_open := hopen
    ready := hready
    full_forward := hforward
    sideWeight := Q.sideWeight
    side_weight_bound := fun i => by rw [hweight i]; exact Q.side_weight_bound i
    value := fullCoupledValue G
    value_continuous := fun i z hz =>
      (contDiffOn_fullCoupledValue Q i z (hclosure i hz.1)
        ⟨hz.2.1, far.packet_ready i z.re hz.2.2⟩).continuousAt.continuousWithinAt
    value_smooth := fun i z hz =>
      (contDiffOn_fullCoupledValue Q i z (hclosure i (subset_closure hz.1))
        ⟨hz.2.le, far.packet_ready i z.re (hready i z hz.1)⟩).contDiffWithinAt
    value_on := fun i sign => (fullCoupledValue_eqOn Q i sign).mono ((N i).coupled_subset sign)
    rawRate := fun i => firstBandScale (A.test i) p
    rate_on := fun i sign l hl => (firstBandScale_eq_rate G hp i sign l hl).mono
      ((N i).coupled_subset sign)
    rawLog := fun i => firstBandLog (A.test i) p
    raw_log_piece := ?_
    raw_log_join := ?_
    scale := fun i => firstBandBiasedScale (A.test i) p bias
    logarithm := fun i => firstBandBiasedLog (A.test i) p bias
    scale_holomorphic := fun i l _ z hz => (hfunctions i z hz l).1
    logarithm_holomorphic := fun i l _ z hz => (hfunctions i z hz l).2.1
    lifted_identity := fun i l z _ hz => (hfunctions i z (subset_closure hz) l).2.2.1
    error := error
    scale_approximation := fun i l z _ hz => (hfunctions i z (subset_closure hz) l).2.2.2.1
    logarithm_approximation := fun i l z _ hz => (hfunctions i z (subset_closure hz) l).2.2.2.2
    comparison := comparison
    comparison_positive := hcomparison
    scale_real_bound := fun i z hz => (hcomparisons i z hz).1
    barrier_bound := ?_
    side_defining := ?_
    positive := ?_
    side_fringe := ?_ }⟩
  · intro i sign j l z hj hz _
    have hjp : j = p := Fin.ext (by change j.val ≤ p.val at hj; omega)
    subst j
    exact firstBandLog_eqOn (E i) hp l sign hz.1
  · intro i sign j hj l z _ _
    have : j.val < p.val := hj
    omega
  · intro i z hz
    rw [hweight i, hpower i]
    exact (hcomparisons i z hz).2
  · intro i sign z hz
    rw [hweight i, hpower i]
    exact hdefining i sign hz
  · intro i z hz
    rw [hweight i, hpower i]
    exact hpositive i z hz
  · intro i z hz hzero
    rw [hweight i, hpower i] at hzero
    exact hfringe i z hz hzero

end Hilbert16.PackageProofs.HolomorphicProxies
