import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorForwardReady
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.ZeroTargets.AnalyticDepth
/-!
# Uniformly bounded proxy starts from the window-start coverage

The proxies' threshold is ready from one common offset past each member's working anchor. That
makes one window per member admissible, and the proxies cover it from one unit past its start.
This bounds every narrowed start by the working anchor plus a common constant, on the original
anchors.
Source: 03-separation.tex:91–112,321–433,1335–1379.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R : PacketRequest m n k b}
  {p : Fin m} {ell : Space m}

/-- The proxies of the original coupled family have one common bound on their starts relative to
the working anchors. -/
theorem leaf_saturated_proxies_with_bounded_starts
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (G : CoupledFamily S.family S.evaluation p ell)
    (Q : CoupledQuantitativeControl G) (source : CoupledSourceEnvelope G) :
    ∃ B : CoupledProxyFamily G, ∃ K : ℝ, ∀ q,
      (B.narrowing q).geometry.commonStart ≤ (S.family.test q).workingAnchor + K := by
  obtain ⟨P⟩ := coupled_holomorphic_proxies_proof G Q source
  obtain ⟨offset, hoffset, ready⟩ := leaf_anchor_forward_ready S P.far.threshold P.far.expressions
  refine ⟨P, offset + 2, fun q => ?_⟩
  have hcs := (S.family.test q).commonStart_lt_workingAnchor
  have hmem := P.full_forward q ((S.family.test q).workingAnchor + offset + 1) (by linarith)
    (fun u hu => ready q u (by linarith)) ((S.family.test q).workingAnchor + offset + 2)
    (by linarith)
  obtain ⟨sign, j, _, hroom, _⟩ := hmem
  have hstart : (P.narrowing q).geometry.commonStart <
      (S.family.test q).workingAnchor + offset + 2 := by
    simpa only [(P.narrowing q).geometry.common_start, Complex.ofReal_re] using hroom.1
  linarith

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
