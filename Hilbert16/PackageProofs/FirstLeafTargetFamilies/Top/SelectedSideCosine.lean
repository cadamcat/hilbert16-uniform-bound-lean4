import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonSideCosine
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonTails
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SelectedLogComparison
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SelectedSuccessorUpgrades
/-!
# Side cosines on the actual earlier selected contours

The original contour family's common bounds give the estimate. Exact
history and narrowing equalities transfer it to each selected side.
Source: 02-flags.tex:581–597,672–690; 03-separation.tex:1080–1092,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint CollarComparison
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- The actual contour history identifies its physical path with the
original controlled contour family. -/
theorem leaf_selected_contour_path {R₁ : PacketRequest m n k b} {p : Fin m} {ell : Space m}
    (S₁ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₁)
    (parent : ℕ → SelectedCoupledPrefix D.pathSupply p ell) {a : ℝ}
    (Z : ∀ q, EarlierChildUpgrade (parent q) a)
    (history : ∀ q, (Z q).contourHistory = S₁.history q) (q : ℕ) :
    SamePacketPath (parent q).test (S₁.family.test q) := by
  have hR : (D.pathSupply.state (Z q).contourHistory).request = R₁ := by
    rw [history q]
    exact S₁.request q
  have hT : HEq ((D.pathSupply.state (Z q).contourHistory).family.test ())
      (S₁.family.test q) := by
    rw [history q]
    exact S₁.tests q
  exact leaf_same_path_trans (Z q).contour_path (leaf_same_path_of_heq hR hT)

/-- One allowed numerical threshold makes every selected earlier side's
rate cosine smaller than a prescribed positive number. -/
theorem leaf_selected_side_rate_cos {R₁ R₂ : PacketRequest m n k b} {p : Fin m} {ell : Space m}
    (S₁ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₁)
    (S₂ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₂)
    (parent : ℕ → SelectedCoupledPrefix D.pathSupply p ell) {a : ℝ}
    (Z : ∀ q, EarlierChildUpgrade (parent q) a)
    (history : ∀ q, (Z q).contourHistory = S₁.history q)
    (same : ∀ q, SamePacketPath (S₂.family.test q) (S₁.family.test q))
    (side : ∀ q sign j u, j ≤ p → ((Z q).selected.geometry.room sign j).start < u →
      ((S₁.family.test q).geometry.room sign j).start < u →
      ((Z q).selected.geometry.room sign j).side u = ((S₁.family.test q).geometry.room sign j).side u)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ S₂.family.threshold.comparisons, e.1 = t.1) ∧
      ∀ q sign (j : Fin m) u, j ≤ p → ((Z q).selected.geometry.room sign j).start < u →
        ((S₁.family.test q).geometry.room sign j).start < u →
        H.Ready (S₂.family.test q).path u →
        (S₂.family.test q).path.rate j u * Real.cos (lateralSign sign *
          (((Z q).selected.geometry.determination sign j).logarithm j
            (atHeight sign u (((Z q).selected.geometry.room sign j).side u))).im) ≤ δ := by
  obtain ⟨H, hH, -, hbound⟩ := Side.uniform_side_rate_cos_threshold S₂.family
    (fun q => (S₁.family.test q).geometry)
    (fun q => (same q).2.1.symm) S₁.family.geometry_error S₁.family.geometry_bound
    S₁.controls.side_weight_bound S₁.family.polylog_bound
    (fun q u hu => S₁.family.geometry_error_bound q u
      ((S₁.family.test q).cut_lt_of_commonStart_lt hu).le) hδ
  refine ⟨H, hH, ?_⟩
  intro q sign j u hj hs ho hready
  have hR : (D.pathSupply.state (Z q).contourHistory).request = R₁ := by
    rw [history q]
    exact S₁.request q
  have hT : HEq ((D.pathSupply.state (Z q).contourHistory).family.test ())
      (S₁.family.test q) := by
    rw [history q]
    exact S₁.tests q
  rw [side q sign j u hj hs ho, (Z q).selected.logarithms sign j,
    leaf_test_logarithm_of_heq hR hT sign j]
  have hrates : (S₂.family.test q).path.rate j u = (S₁.family.test q).path.rate j u := by
    simp only [FreePath.rate]
    rw [(same q).2.1]
  rw [hrates]
  exact hbound q u hready sign j ho

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
