import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SelectedSuccessorUpgrades
/-!
# Common numerical thresholds on exact selected parent states

The selected states retain the family's comparison expressions. Their own
control supplies packet and room readiness at the same numerical threshold.
Source: 03-separation.tex:1211–1287,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- Heterogeneous equality of tests preserves the actual free path. -/
theorem probe_test_path_of_heq {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (hR : R = R') (hT : HEq T T') : T.path = T'.path := by
  cases hR
  exact congrArg PacketTest.path (eq_of_heq hT)

/-- Heterogeneous equality of tests preserves their working anchors. -/
theorem probe_test_anchor_of_heq {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (hR : R = R') (hT : HEq T T') : T.workingAnchor = T'.workingAnchor := by
  cases hR
  exact congrArg PacketTest.workingAnchor (eq_of_heq hT)

/-- Exact histories retain the original family threshold as a value. -/
theorem probe_exact_prefix_threshold {R : PacketRequest m n k b} {p : Fin m} {ell : Space m}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (exact₀ : S.Exact) (M : SelectedCoupledPrefix D.pathSupply p ell) (i : ℕ)
    (history : M.history = S.history i) : M.family.threshold = S.family.threshold := by
  obtain ⟨bounds, hstate⟩ := exact₀ i
  change (D.pathSupply.state M.history).family.threshold = S.family.threshold
  have hthreshold : (D.pathSupply.state (S.history i)).family.threshold = S.family.threshold :=
    congrArg (fun st : PacketPathState C => st.family.threshold) hstate
  exact (congrArg (fun h : D.pathSupply.History =>
    (D.pathSupply.state h).family.threshold) history).trans hthreshold

/-- A common far threshold restricts to the actual selected parent coupling
with exactly the same comparisons, without rechoosing any numerical onset. -/
def probe_exact_prefix_far {R : PacketRequest m n k b} {p : Fin m} {ell : Space m}
    {S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R}
    {G : CoupledFamily S.family S.evaluation p ell} (Q : CoupledQuantitativeControl G)
    (P : SelectedCoupledFamily D.pathSupply G) (exact₀ : S.Exact)
    (history : ∀ i, (P.selected i).history = S.history i)
    (control : ∀ i, (P.selected i).control.far.threshold = Q.far.threshold)
    (H : CoupledFarThreshold G)
    (base : ∀ i u, H.threshold.Ready (S.family.test i).path u →
      Q.far.threshold.Ready (S.family.test i).path u) (i : ℕ) :
    CoupledFarThreshold (P.selected i).coupled where
  threshold := H.threshold
  expressions := by
    rw [probe_exact_prefix_threshold S exact₀ (P.selected i) i (history i)]
    exact H.expressions
  packet_ready := by
    intro _ u hr
    have hp := probe_test_path_of_heq (P.request i) (P.tests i)
    apply (P.selected i).control.far.packet_ready () u
    rw [control i, hp]
    exact base i u (by rwa [hp] at hr)

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
