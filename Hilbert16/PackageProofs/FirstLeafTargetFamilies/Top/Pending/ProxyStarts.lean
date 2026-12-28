import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ProbeFamiliesData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ProxySaturation.BoundedStarts
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ProxySourceTail
/-!
# Common starting positions in the positive-depth proxy construction

The corrections on a domain with extra room and the inward side construction
must retain a common allowance relative to the original working anchors.
Source: 03-separation.tex:410–433,1335–1379.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R : PacketRequest m n k b}
  {p : Fin m} {ell : Space m}

/-- Apply the common proxy construction to all nonnegative reanchorings.
One numerical shift pays its single resulting threshold, while originally
eligible members keep their full backstep windows without a shift.
Source: 03-separation.tex:91–112,410–433,1335–1379. -/
theorem leaf_selected_proxies_with_bounded_starts
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (G : CoupledFamily S.family S.evaluation p ell)
    (Q : CoupledQuantitativeControl G) (source : CoupledSourceEnvelope G)
    (hp : 0 < p.val) :
    ∃ B : CoupledProxyFamily G, ∃ K : ℝ, ∀ q,
      (B.narrowing q).geometry.commonStart ≤ (S.family.test q).workingAnchor + K := by
  exact leaf_saturated_proxies_with_bounded_starts S G Q source

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
