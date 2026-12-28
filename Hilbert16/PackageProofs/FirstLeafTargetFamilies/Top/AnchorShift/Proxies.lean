import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Shifted
/-!
# Proxy and growth bounds after a common anchor shift

The shift adds the same amount to the working anchor and the backstep.
Paths, geometry, coupled functions and sources retain their original values.
Source: 03-separation.tex:91–112,959–977,1243–1256,1380–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies.AnchorShift
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} (G : CoupledFamily A E p ell) (d : ℝ) (hd : 0 ≤ d)

private theorem shifted_start (T : PacketTest F n b R) (d : ℝ) (hd : 0 ≤ d) :
    T.workingAnchor - R.backstep ≤ T.workingAnchor + d - (R.backstep + d) := by
  linarith

noncomputable def shiftedProxies (B₀ : CoupledProxyFamily G)
    (hnarrow : ∀ i, (B₀.narrowing i).geometry.commonStart <
      (A.test i).workingAnchor + d - R.backstep) :
    CoupledProxyFamily (shiftedCoupled G d hd) where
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
    ⟨hz.1, (shifted_start (A.test i) d hd).trans hz.2.1, hz.2.2⟩
  value_smooth := fun i => (B₀.value_smooth i).mono fun _ hz =>
    ⟨hz.1, (shifted_start (A.test i) d hd).trans_lt hz.2⟩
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

noncomputable def shiftedGrowth (B₀ : CoupledProxyFamily G)
    (g₀ : CoupledProxyGrowth G B₀)
    (hnarrow : ∀ i, (B₀.narrowing i).geometry.commonStart <
      (A.test i).workingAnchor + d - R.backstep)
    :
    CoupledProxyGrowth (shiftedCoupled G d hd)
      (shiftedProxies G d hd B₀ hnarrow) where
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
    g₀.growth i z hz hr ((add_le_add (shifted_start (A.test i) d hd) le_rfl).trans hu)
  side_growth := fun i z hz hx hr hu =>
    g₀.side_growth i z hz hx hr ((add_le_add (shifted_start (A.test i) d hd) le_rfl).trans_lt hu)
  safe_columns := fun i col hu hr =>
    g₀.safe_columns i col ((add_le_add (shifted_start (A.test i) d hd) le_rfl).trans hu) hr

end Hilbert16.PackageProofs.FirstLeafTargetFamilies.AnchorShift
