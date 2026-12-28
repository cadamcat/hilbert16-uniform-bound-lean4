import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ProxyAnchorProduct.BoundedStarts
/-!
# Common starting positions at positive coupling depth

All later working anchors keep the same actual paths and packet data.
Eligible original anchors use unshifted copies, while the remaining
members use one common later increment.
Source: 03-separation.tex:91–112,410–433,1335–1379.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R : PacketRequest m n k b}
  {p : Fin m} {ell : Space m}

/-- Choose common proxies on all nonnegative anchor shifts before selecting
one copy of each original test. A common readiness offset bounds their
starts and preserves every eligible original backstep.
Source: 03-separation.tex:91–112,410–433,1357–1379. -/
theorem probe_selected_proxies_with_bounded_starts
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (G : CoupledFamily S.family S.evaluation p ell)
    (Q : CoupledQuantitativeControl G) (source : CoupledSourceEnvelope G)
    (hp : 0 < p.val) :
    ∃ B : CoupledProxyFamily G, ∃ K : ℝ, ∀ q,
      (B.narrowing q).geometry.commonStart ≤ (S.family.test q).workingAnchor + K := by
  exact probe_bounded_proxy_starts_of_all_anchors G Q source hp

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
