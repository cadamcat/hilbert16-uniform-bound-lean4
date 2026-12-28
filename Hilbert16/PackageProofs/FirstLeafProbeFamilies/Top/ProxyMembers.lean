import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CouplingMembers
/-!
# The same proxies and raw upgrade on each member

Restriction keeps the functions, narrowed geometry, far threshold and all
numerical constants. Source: 03-separation.tex:901–907,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

variable {R : PacketRequest m n k b} {p : Fin m} {ell : Space m}
  {S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R}
  {G : CoupledFamily S.family S.evaluation p ell}

/-- A proxy family restricts without another analytic construction. -/
def probeProxyMember (B : CoupledProxyFamily G) (q : ℕ) :
    CoupledProxyFamily (probeCoupledMember G q) where
  far := probeFarMember B.far q
  narrowing := fun _ => B.narrowing q
  domain_open := fun _ => B.domain_open q
  ready := fun _ => B.ready q
  full_forward := fun _ => B.full_forward q
  sideWeight := B.sideWeight
  side_weight_bound := fun _ => B.side_weight_bound q
  value := fun _ => B.value q
  value_continuous := fun _ => B.value_continuous q
  value_smooth := fun _ => B.value_smooth q
  value_on := fun _ => B.value_on q
  rawRate := fun _ => B.rawRate q
  rate_on := fun _ => B.rate_on q
  rawLog := fun _ => B.rawLog q
  raw_log_piece := fun _ => B.raw_log_piece q
  raw_log_join := fun _ => B.raw_log_join q
  scale := fun _ => B.scale q
  logarithm := fun _ => B.logarithm q
  scale_holomorphic := fun _ => B.scale_holomorphic q
  logarithm_holomorphic := fun _ => B.logarithm_holomorphic q
  lifted_identity := fun _ => B.lifted_identity q
  error := B.error
  scale_approximation := fun _ => B.scale_approximation q
  logarithm_approximation := fun _ => B.logarithm_approximation q
  comparison := B.comparison
  comparison_positive := B.comparison_positive
  scale_real_bound := fun _ => B.scale_real_bound q
  barrier_bound := fun _ => B.barrier_bound q
  side_defining := fun _ => B.side_defining q
  positive := fun _ => B.positive q
  side_fringe := fun _ => B.side_fringe q

/-- The member's raw upgrade has exactly the family's constants and margin. -/
def probeUpgradeMember (B : CoupledProxyFamily G) (U : PrecedingTransitionUpgrade G B)
    (q : ℕ) : PrecedingTransitionUpgrade (probeCoupledMember G q) (probeProxyMember B q) where
  constant := U.constant
  constant_positive := U.constant_positive
  precision := U.precision
  precision_positive := U.precision_positive
  anchorMargin := U.anchorMargin
  anchorMargin_nonnegative := U.anchorMargin_nonnegative
  far := probeFarMember U.far q
  bound := fun _ => U.bound q

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
