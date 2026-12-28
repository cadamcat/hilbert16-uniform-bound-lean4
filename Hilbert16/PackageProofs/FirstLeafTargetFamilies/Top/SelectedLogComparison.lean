import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonBackgrounds
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonLogSensitivity
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonTails
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SelectedUniformUpgrades
/-!
# Logarithm comparison on the actual selected earlier geometry

The common bounds belong to the original controlled contour family. A
selected narrowing keeps those determinations on subsets of their domains.
Source: 02-flags.tex:735–760; 03-separation.tex:1080–1092,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint CollarComparison
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- Request and test equality identify the original room domains. -/
theorem leaf_test_room_domain_of_heq {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (hR : R = R') (hT : HEq T T') (sign : Bool) (j : Fin m) :
    (T.geometry.room sign j).domain = (T'.geometry.room sign j).domain := by
  cases hR
  rw [eq_of_heq hT]

/-- Request and test equality identify every logarithm determination. -/
theorem leaf_test_logarithm_of_heq {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (hR : R = R') (hT : HEq T T') (sign : Bool) (j : Fin m) :
    (T.geometry.determination sign j).logarithm =
      (T'.geometry.determination sign j).logarithm := by
  cases hR
  rw [eq_of_heq hT]

/-- Original controlled contour families supply one numerical logarithm
comparison before every member and every point of the selected domains. -/
theorem leaf_selected_log_comparison {R₁ R₂ : PacketRequest m n k b} {p : Fin m} {ell : Space m}
    (S₁ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₁)
    (S₂ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₂)
    (parent : ℕ → SelectedCoupledPrefix D.pathSupply p ell) {a : ℝ}
    (Z : ∀ q, EarlierChildUpgrade (parent q) a)
    (history : ∀ q, (Z q).contourHistory = S₁.history q)
    (same : ∀ q, SamePacketPath (S₂.family.test q) (S₁.family.test q))
    (order₁ : 2 ≤ R₁.taylorOrder) (order₂ : 2 ≤ R₂.taylorOrder) :
    ∃ (Csens : ℝ), 0 < Csens ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ S₂.family.threshold.comparisons, e.1 = t.1) ∧
      ∀ q sign (j l : Fin m) z, j ≤ l →
        z ∈ ((S₂.family.test q).geometry.room sign j).domain →
        z ∈ ((Z q).selected.geometry.room sign j).domain → |z.im| ≤ 1 →
        H.Ready (S₂.family.test q).path z.re →
        ‖((Z q).selected.geometry.determination sign j).logarithm l z -
            ((S₂.family.test q).geometry.determination sign j).logarithm l z‖ ≤
          Csens * (S₂.family.test q).path.rate l z.re * |z.im| ^ 3 := by
  let L : ℝ := ((R₂.taylorOrder + 1 : ℕ) : ℝ) * S₂.family.commonBound +
    ((R₁.taylorOrder + 1 : ℕ) : ℝ) * S₁.family.commonBound
  have hL : 0 ≤ L := by
    have h₁ := S₁.family.commonBound_positive.le
    have h₂ := S₂.family.commonBound_positive.le
    dsimp [L]
    positivity
  have hdiff : ∀ q sign (j l : Fin m) z,
      z ∈ ((S₂.family.test q).geometry.room sign j).domain →
      z ∈ ((S₁.family.test q).geometry.room sign j).domain → |z.im| ≤ 1 →
      ‖((S₁.family.test q).geometry.determination sign j).background z l -
          ((S₂.family.test q).geometry.determination sign j).background z l‖ ≤ L * |z.im| ^ 3 := by
    intro q sign j l z hz₂ hz₁ hv
    rw [norm_sub_rev]
    exact background_cubic (l := l) S₂.family q S₁.family q p.pos order₂ order₁
      (same q).2.2.1 hz₂ hz₁ hv
  obtain ⟨Csens, hC, hsens⟩ := uniform_log_sensitivity S₂.family
    (fun q => (S₁.family.test q).geometry) (fun q => (same q).1)
    (fun q => (same q).2.1) hL hdiff
    (fun q i u hu => abs_deriv_background S₂.family q p.pos i hu)
    S₁.family.geometry_error S₁.family.geometry_bound S₁.family.polylog_bound
    (fun q u hu => S₁.family.geometry_error_bound q u
      ((S₁.family.test q).cut_lt_of_commonStart_lt hu).le)
  obtain ⟨H, hH, -, hbound⟩ := (eventually_readyFilter_iff S₂.family _).mp hsens
  refine ⟨Csens, hC, H, hH, ?_⟩
  intro q sign j l z hjl hz₂ hzold hv hready
  have hR : (D.pathSupply.state (Z q).contourHistory).request = R₁ := by
    rw [history q]
    exact S₁.request q
  have hT : HEq ((D.pathSupply.state (Z q).contourHistory).family.test ())
      (S₁.family.test q) := by
    rw [history q]
    exact S₁.tests q
  have hz₁ : z ∈ ((S₁.family.test q).geometry.room sign j).domain := by
    rw [← leaf_test_room_domain_of_heq hR hT sign j]
    exact (Z q).selected.domains sign j hzold
  rw [(Z q).selected.logarithms sign j, leaf_test_logarithm_of_heq hR hT sign j]
  have hstart : (S₂.family.test q).geometry.commonStart < z.re := by
    rw [← (S₂.family.test q).geometry.common_start sign j]
    exact hz₂.1
  exact hbound q z.re hstart hready sign j l z hjl hz₂ hz₁ hv rfl

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
