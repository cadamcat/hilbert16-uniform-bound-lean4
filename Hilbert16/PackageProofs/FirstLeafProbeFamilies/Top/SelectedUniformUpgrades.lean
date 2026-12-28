import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ExactPrefixFar
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ExactProxyGeometry
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SelectedSuccessorUpgrades
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SuccessorChildUpgrade
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.UniformSuccessorFar
/-!
# Earlier-child records with one common parent threshold

The bounded successor construction supplies the proxy starts and the
readiness onset before all members. Exact history restriction preserves
these values. Source: 03-separation.tex:901–907,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- A single numerical far threshold serves all actual parent records,
with the same decay constants and exact successor contour histories. -/
theorem probe_selected_uniform_upgrades_controlled {R R₁ : PacketRequest m n k b}
    {p : Fin m} {ell : Space m} {a : ℝ} {hp : p.val + 1 < m}
    {S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R}
    {S₁ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₁}
    {G : CoupledFamily S.family S.evaluation p ell}
    (Q : CoupledQuantitativeControl G) (P : SelectedCoupledFamily D.pathSupply G)
    (exact₀ : S.Exact) (history₀ : ∀ i, (P.selected i).history = S.history i)
    (control₀ : ∀ i, (P.selected i).control.far.threshold = Q.far.threshold)
    (G₁ : CoupledFamily S₁.family S₁.evaluation ⟨p.val + 1, hp⟩ (Function.update ell p a))
    (Q₁ : CoupledQuantitativeControl G₁) (P₁ : SelectedCoupledFamily D.pathSupply G₁)
    (B : CoupledProxyFamily G₁) (U : PrecedingTransitionUpgrade G₁ B)
    (shift : ℝ) (successor : S.Successor shift S₁) (exact₁ : S₁.Exact)
    (zero : CoupledSubtreeZero C ⟨p.val + 1, hp⟩ (Function.update ell p a))
    (clock : ∃ t ∈ S.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (offset K : ℝ)
    (anchor : ∀ i, (S₁.family.test i).workingAnchor ≤ (S₁.family.test i).path.anchor + offset)
    (starts : ∀ i, (B.narrowing i).geometry.commonStart ≤ (S₁.family.test i).workingAnchor + K) :
    ∃ (H : CoupledFarThreshold G) (Z : ∀ i, EarlierChildUpgrade (P.selected i) a),
      ∀ i, (Z i).constant = U.constant ∧ (Z i).precision = U.precision ∧
        (Z i).contourHistory = S₁.history i ∧ (Z i).far.threshold = H.threshold ∧
        (Z i).contourLevel = ⟨p.val + 1, hp⟩ ∧
        (∀ j, j ≤ p → (Z i).selected.geometry.epsilon j = S₁.controls.epsilon j) ∧
        ∀ sign j u, j ≤ p → ((Z i).selected.geometry.room sign j).start < u →
          ((S₁.family.test i).geometry.room sign j).start < u →
          ((Z i).selected.geometry.room sign j).good u = ((S₁.family.test i).geometry.room sign j).good u ∧
          ((Z i).selected.geometry.room sign j).collarWidth u =
            ((S₁.family.test i).geometry.room sign j).collarWidth u ∧
          ((Z i).selected.geometry.room sign j).side u = ((S₁.family.test i).geometry.room sign j).side u := by
  obtain ⟨H, hbase, hchildren⟩ := probe_uniform_successor_far G Q G₁ Q₁
    (Nat.succ_pos p.val) B U (fun i => (successor i).1) clock offset K anchor starts
  have joins : ∀ j ∈ R₁.retainedJoins, j < (⟨p.val + 1, hp⟩ : Fin m) := by
    intro j hj
    exact (P₁.selected 0).no_later_joins j (by
      change j ∈ (P₁.selected 0).request.retainedJoins
      rwa [P₁.request 0])
  have each (i : ℕ) : ∃ Z : EarlierChildUpgrade (P.selected i) a,
      Z.constant = U.constant ∧ Z.precision = U.precision ∧
        Z.contourHistory = S₁.history i ∧ Z.far.threshold = H.threshold ∧
        Z.contourLevel = ⟨p.val + 1, hp⟩ ∧
        (∀ j, j ≤ p → Z.selected.geometry.epsilon j = S₁.controls.epsilon j) ∧
        ∀ sign j u, j ≤ p → (Z.selected.geometry.room sign j).start < u →
          ((S₁.family.test i).geometry.room sign j).start < u →
          (Z.selected.geometry.room sign j).good u = ((S₁.family.test i).geometry.room sign j).good u ∧
          (Z.selected.geometry.room sign j).collarWidth u =
            ((S₁.family.test i).geometry.room sign j).collarWidth u ∧
          (Z.selected.geometry.room sign j).side u = ((S₁.family.test i).geometry.room sign j).side u := by
    obtain ⟨M, B', U', hhist, hreq, htest, hlift, hK, hc, hmargin, hfar, hstart, heps, hrooms⟩ :=
      probe_exact_proxy_geometry_controlled exact₁ G₁ Q₁ joins B U i
    have hparent := probe_same_path_of_heq (P.request i) (P.tests i)
    have hchild := probe_same_path_of_heq hreq htest
    have hsame : SamePacketPath (P.selected i).test M.test :=
      probe_same_path_trans (probe_same_path_trans hparent (successor i).1)
        (probe_same_path_symm hchild)
    have hlifts : (M.evaluation ()).lift = ((P.selected i).evaluation ()).lift :=
      hlift.trans ((successor i).2.2.1.trans (P.lifts i).symm)
    have hzero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) a) := by
      rw [Hilbert16.Blueprint.child_label_next_prefix p ell a hp]
      exact zero
    let far := probe_exact_prefix_far Q P exact₀ history₀ control₀ H hbase i
    have hpPath := probe_test_path_of_heq (P.request i) (P.tests i)
    have hmPath := probe_test_path_of_heq hreq htest
    have hmAnchor := probe_test_anchor_of_heq hreq htest
    have hread (u : ℝ) (hr : far.threshold.Ready (P.selected i).test.path u) :
        (B.narrowing i).geometry.commonStart < u ∧
        (S₁.family.test i).workingAnchor + U.anchorMargin ≤ u ∧
        U.far.threshold.Ready (S₁.family.test i).path u := by
      apply hchildren i u
      change H.threshold.Ready (P.selected i).test.path u at hr
      rwa [hpPath] at hr
    have hstarts : ∀ u, (P.selected i).test.path.start < u →
        far.threshold.Ready (P.selected i).test.path u →
        ∀ sign j, ((B'.narrowing ()).geometry.room sign j).start < u := by
      intro u _ hr sign j
      rw [(B'.narrowing ()).geometry.common_start, hstart]
      exact (hread u hr).1
    have hready : ∀ u, (B'.narrowing ()).geometry.commonStart < u →
        far.threshold.Ready (P.selected i).test.path u →
        M.test.workingAnchor + U'.anchorMargin ≤ u ∧
        U'.far.threshold.Ready M.test.path u := by
      intro u _ hr
      rw [hmAnchor, hmargin, hfar, hmPath]
      exact (hread u hr).2
    let Z := probe_successor_child_upgrade (P.selected i) M hsame hlifts B' U' hzero
      far hstarts hready
    refine ⟨Z, hK, hc, hhist, rfl, rfl, ?_, ?_⟩
    · intro j hj
      exact (heps j (by change j.val < p.val + 1; exact Nat.lt_succ_of_le hj)).trans
        (S₁.controls.epsilon_fixed i j)
    · intro sign j u hj hu hv
      exact hrooms sign j u (by change j.val < p.val + 1; exact Nat.lt_succ_of_le hj) hu hv
  choose Z hZ using each
  exact ⟨H, Z, hZ⟩

/-- A single numerical far threshold serves all actual parent records,
with the same decay constants and exact successor contour histories. -/
theorem probe_selected_uniform_upgrades {R R₁ : PacketRequest m n k b}
    {p : Fin m} {ell : Space m} {a : ℝ} {hp : p.val + 1 < m}
    {S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R}
    {S₁ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₁}
    {G : CoupledFamily S.family S.evaluation p ell}
    (Q : CoupledQuantitativeControl G) (P : SelectedCoupledFamily D.pathSupply G)
    (exact₀ : S.Exact) (history₀ : ∀ i, (P.selected i).history = S.history i)
    (control₀ : ∀ i, (P.selected i).control.far.threshold = Q.far.threshold)
    (G₁ : CoupledFamily S₁.family S₁.evaluation ⟨p.val + 1, hp⟩ (Function.update ell p a))
    (Q₁ : CoupledQuantitativeControl G₁) (P₁ : SelectedCoupledFamily D.pathSupply G₁)
    (B : CoupledProxyFamily G₁) (U : PrecedingTransitionUpgrade G₁ B)
    (shift : ℝ) (successor : S.Successor shift S₁) (exact₁ : S₁.Exact)
    (zero : CoupledSubtreeZero C ⟨p.val + 1, hp⟩ (Function.update ell p a))
    (clock : ∃ t ∈ S.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (offset K : ℝ)
    (anchor : ∀ i, (S₁.family.test i).workingAnchor ≤ (S₁.family.test i).path.anchor + offset)
    (starts : ∀ i, (B.narrowing i).geometry.commonStart ≤ (S₁.family.test i).workingAnchor + K) :
    ∃ (H : CoupledFarThreshold G) (Z : ∀ i, EarlierChildUpgrade (P.selected i) a),
      ∀ i, (Z i).constant = U.constant ∧ (Z i).precision = U.precision ∧
        (Z i).contourHistory = S₁.history i ∧ (Z i).far.threshold = H.threshold := by
  obtain ⟨H, Z, hZ⟩ := probe_selected_uniform_upgrades_controlled Q P exact₀ history₀ control₀
    G₁ Q₁ P₁ B U shift successor exact₁ zero clock offset K anchor starts
  exact ⟨H, Z, fun i => ⟨(hZ i).1, (hZ i).2.1, (hZ i).2.2.1, (hZ i).2.2.2.1⟩⟩

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
