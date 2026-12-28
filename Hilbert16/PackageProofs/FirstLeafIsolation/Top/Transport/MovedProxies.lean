import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafIsolation.Top.Transport.Moved
/-!
# Proxy and growth transport on a fixed coupling

Only the working anchor and available backstep change.
Source: 03-separation.tex:106–112,799–817,1243–1256.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FirstLeafIsolation.Backstep

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {A : ControlledPacketTests F b R Unit} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} (G : CoupledFamily A E p ell)
  (B : ℝ) (hle : R.backstep ≤ B) (a : ℝ)
  (ha : ∀ i, (A.test i).workingAnchor ≤ a)
  (hord : ∀ i, (A.test i).ordinary.start ≤ a - B)
  (hpath : ∀ i, (A.test i).path.start ≤ a - B)
  (hgeo : ∀ i, (A.test i).workingAnchor - R.backstep = a - B)

noncomputable def movedProxies (B₀ : CoupledProxyFamily G) :
    CoupledProxyFamily (movedCoupled B hle a ha hord hpath hgeo G) where
  far := {
    threshold := B₀.far.threshold
    expressions := B₀.far.expressions
    packet_ready := B₀.far.packet_ready }
  narrowing := B₀.narrowing
  domain_open := B₀.domain_open
  ready := B₀.ready
  full_forward := B₀.full_forward
  sideWeight := B₀.sideWeight
  side_weight_bound := B₀.side_weight_bound
  value := B₀.value
  value_continuous := fun i => (B₀.value_continuous i).mono fun _ hz =>
    ⟨hz.1, (hgeo i).le.trans hz.2.1, hz.2.2⟩
  value_smooth := fun i => (B₀.value_smooth i).mono fun _ hz =>
    ⟨hz.1, lt_of_le_of_lt (hgeo i).le hz.2⟩
  value_on := B₀.value_on
  rawRate := B₀.rawRate
  rate_on := B₀.rate_on
  rawLog := B₀.rawLog
  raw_log_piece := B₀.raw_log_piece
  raw_log_join := B₀.raw_log_join
  scale := B₀.scale
  logarithm := B₀.logarithm
  scale_holomorphic := B₀.scale_holomorphic
  logarithm_holomorphic := B₀.logarithm_holomorphic
  lifted_identity := B₀.lifted_identity
  error := B₀.error
  scale_approximation := B₀.scale_approximation
  logarithm_approximation := B₀.logarithm_approximation
  comparison := B₀.comparison
  comparison_positive := B₀.comparison_positive
  scale_real_bound := B₀.scale_real_bound
  barrier_bound := B₀.barrier_bound
  side_defining := B₀.side_defining
  positive := B₀.positive
  side_fringe := B₀.side_fringe

noncomputable def movedGrowth (B₀ : CoupledProxyFamily G)
    (g₀ : CoupledProxyGrowth G B₀) :
    CoupledProxyGrowth (movedCoupled B hle a ha hord hpath hgeo G)
      (movedProxies G B hle a ha hord hpath hgeo B₀) where
  far := {
    threshold := g₀.far.threshold
    expressions := g₀.far.expressions
    packet_ready := g₀.far.packet_ready }
  proxy_ready := g₀.proxy_ready
  backstep := g₀.backstep
  backstep_nonnegative := g₀.backstep_nonnegative
  backstep_root := g₀.backstep_root
  backstep_pos := g₀.backstep_pos
  constant := g₀.constant
  constant_positive := g₀.constant_positive
  growth := fun i z hz hr hu =>
    g₀.growth i z hz hr ((add_le_add ((hgeo i).le) (le_refl g₀.backstep)).trans hu)
  side_growth := fun i z hz hx hr hu =>
    g₀.side_growth i z hz hx hr (lt_of_le_of_lt (add_le_add ((hgeo i).le) (le_refl g₀.backstep)) hu)
  safe_columns := fun i col hu hr =>
    g₀.safe_columns i col ((add_le_add ((hgeo i).le) (le_refl g₀.backstep)).trans hu) hr

end Hilbert16.PackageProofs.FirstLeafIsolation.Backstep
