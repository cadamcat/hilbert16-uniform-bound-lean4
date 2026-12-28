import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ProbeFamiliesData
import Hilbert16.Blueprint.FlagCalculus.Sources.CoupledHolomorphicProxies
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
/-!
# Common proxy starts from the window-start coverage

Forward readiness makes one window per member admissible, past the member's start, past one far
position and past a fixed distance after the anchor (the largest value of the threshold), and the proxies
cover it from one unit past its start. The far position lies a fixed distance after the anchor floor, so
every narrowed start is at most the working anchor plus a common constant.
Source: 03-separation.tex:91–112,321–433,1335–1379.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {A : ControlledPacketTests F b R ℕ} {E : ∀ q, PacketEvaluation C (A.test q)}
  {p : Fin m} {ell : Space m}

theorem probe_bounded_proxy_starts_of_all_anchors (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (source : CoupledSourceEnvelope G) (hp : 0 < p.val) :
    ∃ B : CoupledProxyFamily G, ∃ K : ℝ, ∀ q,
      (B.narrowing q).geometry.commonStart ≤ (A.test q).workingAnchor + K := by
  obtain ⟨B⟩ := coupled_holomorphic_proxies G Q source
  obtain ⟨T, hT⟩ := Q.forward_ready hp B.far.threshold B.far.expressions
  have hV0 : 0 ≤ B.far.threshold.largestValue := B.far.threshold.largestValue_nonneg
  refine ⟨B, B.far.threshold.largestValue + |T| + |A.anchorFloor| + 3, fun q => ?_⟩
  have hcw := (A.test q).commonStart_lt_workingAnchor
  have haw := (A.test q).working_anchor_after_tuning
  have hfloor := A.anchor_floor q
  have hT₁ := le_abs_self T
  have hF₁ := le_abs_self A.anchorFloor
  have hTa := abs_nonneg T
  have hFa := abs_nonneg A.anchorFloor
  -- one window: past the start, the far position and the largest value after the anchor
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (A.test q).workingAnchor + B.far.threshold.largestValue +
      |T| + |A.anchorFloor| + 1 := ⟨_, rfl⟩
  have hmem := B.full_forward q a (by linarith)
    (fun u hu => hT q u (by linarith) (by linarith)
      (fun e he _ => by linarith [B.far.threshold.le_largestValue he])) (a + 1) le_rfl
  obtain ⟨sign, j, _, hroom, _⟩ := hmem
  have hstart : (B.narrowing q).geometry.commonStart < a + 1 := by
    simpa only [(B.narrowing q).geometry.common_start, Complex.ofReal_re] using hroom.1
  linarith

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
