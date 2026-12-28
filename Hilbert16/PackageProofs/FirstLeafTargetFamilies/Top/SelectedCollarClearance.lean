import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonBackgrounds
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonClearUniform
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonLogSensitivity
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonTails
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SelectedGoodsComparison
/-!
# Clearance on the actual selected earlier contour

The original controlled contour families give one sensitivity constant and
one clearance threshold. Retained room values move both collar boundaries
to the actual earlier narrowing.
Source: 02-flags.tex:581–597,735–760; 03-separation.tex:1080–1092,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint CollarComparison
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- The two original controlled families have one logarithm sensitivity
constant on all common band domains. -/
theorem leaf_controlled_contour_log_sensitivity {R₁ R₂ : PacketRequest m n k b}
    (S₁ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₁)
    (S₂ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₂)
    (p : Fin m) (same : ∀ q, SamePacketPath (S₂.family.test q) (S₁.family.test q))
    (order₁ : 2 ≤ R₁.taylorOrder) (order₂ : 2 ≤ R₂.taylorOrder) :
    ∃ Csens : ℝ, 0 < Csens ∧ ∀ᶠ x in readyFilter S₂.family, ∀ sign (j l : Fin m) z,
      j ≤ l → z ∈ ((S₂.family.test x.1).geometry.room sign j).domain →
      z ∈ ((S₁.family.test x.1).geometry.room sign j).domain → |z.im| ≤ 1 → z.re = x.2 →
      ‖((S₁.family.test x.1).geometry.determination sign j).logarithm l z -
        ((S₂.family.test x.1).geometry.determination sign j).logarithm l z‖ ≤
        Csens * (S₂.family.test x.1).path.rate l x.2 * |z.im| ^ 3 := by
  let L : ℝ := ((R₂.taylorOrder + 1 : ℕ) : ℝ) * S₂.family.commonBound +
    ((R₁.taylorOrder + 1 : ℕ) : ℝ) * S₁.family.commonBound
  have hL : 0 ≤ L := by
    have h₁ := S₁.family.commonBound_positive.le
    have h₂ := S₂.family.commonBound_positive.le
    dsimp [L]; positivity
  have hdiff : ∀ q sign (j l : Fin m) z,
      z ∈ ((S₂.family.test q).geometry.room sign j).domain →
      z ∈ ((S₁.family.test q).geometry.room sign j).domain → |z.im| ≤ 1 →
      ‖((S₁.family.test q).geometry.determination sign j).background z l -
        ((S₂.family.test q).geometry.determination sign j).background z l‖ ≤ L * |z.im| ^ 3 := by
    intro q sign j l z hz₂ hz₁ hv
    rw [norm_sub_rev]
    exact background_cubic (l := l) S₂.family q S₁.family q p.pos order₂ order₁
      (same q).2.2.1 hz₂ hz₁ hv
  exact uniform_log_sensitivity S₂.family
    (fun q => (S₁.family.test q).geometry) (fun q => (same q).1) (fun q => (same q).2.1)
    hL hdiff (fun q i u hu => abs_deriv_background S₂.family q p.pos i hu)
    S₁.family.geometry_error S₁.family.geometry_bound S₁.family.polylog_bound
    (fun q u hu => S₁.family.geometry_error_bound q u
      ((S₁.family.test q).cut_lt_of_commonStart_lt hu).le)

/-- One threshold puts the new lower collar boundary above the old upper
collar boundary, and its upper boundary below the old side. -/
theorem leaf_selected_collar_clearance {R₁ R₂ : PacketRequest m n k b} {p : Fin m} {ell : Space m}
    (S₁ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₁)
    (S₂ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₂)
    (parent : ℕ → SelectedCoupledPrefix D.pathSupply p ell) {a : ℝ}
    (Z : ∀ q, EarlierChildUpgrade (parent q) a)
    (same : ∀ q, SamePacketPath (S₂.family.test q) (S₁.family.test q))
    (order₁ : 2 ≤ R₁.taylorOrder) (order₂ : 2 ≤ R₂.taylorOrder)
    (epsilon : ∀ q, 2 * (S₂.family.test q).geometry.epsilon p ≤ (S₁.family.test q).geometry.epsilon p)
    {lf : Filter (ℕ × ℝ)} (hl : lf ≤ readyFilter S₂.family)
    (data : ∀ᶠ x in lf, ∀ sign (j : Fin m), j ≤ p →
      ((S₂.family.test x.1).geometry.room sign j).start < x.2 ∧
      ((Z x.1).selected.geometry.room sign j).start < x.2 ∧
      ((S₁.family.test x.1).geometry.room sign j).start < x.2 ∧
      ((S₂.family.test x.1).geometry.room sign j).good x.2 < ((Z x.1).selected.geometry.room sign j).side x.2 ∧
      ((Z x.1).selected.geometry.room sign j).good x.2 < ((S₂.family.test x.1).geometry.room sign j).side x.2)
    (rooms : ∀ q sign j u, j ≤ p → ((Z q).selected.geometry.room sign j).start < u →
      ((S₁.family.test q).geometry.room sign j).start < u →
      ((Z q).selected.geometry.room sign j).good u = ((S₁.family.test q).geometry.room sign j).good u ∧
      ((Z q).selected.geometry.room sign j).collarWidth u = ((S₁.family.test q).geometry.room sign j).collarWidth u ∧
      ((Z q).selected.geometry.room sign j).side u = ((S₁.family.test q).geometry.room sign j).side u) :
    ∀ᶠ x in lf, ∀ sign,
      ((Z x.1).selected.geometry.room sign p).start < x.2 ∧
      ((Z x.1).selected.geometry.room sign p).good x.2 + ((Z x.1).selected.geometry.room sign p).collarWidth x.2 ≤
        ((S₂.family.test x.1).geometry.room sign p).good x.2 - ((S₂.family.test x.1).geometry.room sign p).collarWidth x.2 ∧
      ((S₂.family.test x.1).geometry.room sign p).good x.2 + ((S₂.family.test x.1).geometry.room sign p).collarWidth x.2 <
        ((Z x.1).selected.geometry.room sign p).side x.2 := by
  obtain ⟨Csens, hC, hsens⟩ := leaf_controlled_contour_log_sensitivity S₁ S₂ p same order₁ order₂
  let εlow : ℝ := min (S₁.controls.epsilon p) (S₂.controls.epsilon p)
  have hεlow : 0 < εlow := lt_min (S₁.controls.epsilon_positive p) (S₂.controls.epsilon_positive p)
  have hεG : ∀ q, εlow ≤ (S₁.family.test q).geometry.epsilon p := by
    intro q; rw [S₁.controls.epsilon_fixed]; exact min_le_left _ _
  have hεA : ∀ q, εlow ≤ (S₂.family.test q).geometry.epsilon p := by
    intro q; rw [S₂.controls.epsilon_fixed]; exact min_le_right _ _
  have hstart : ∀ᶠ x in lf, ∀ sign,
      ((S₂.family.test x.1).geometry.room sign p).start < x.2 ∧
      ((S₁.family.test x.1).geometry.room sign p).start < x.2 := by
    filter_upwards [data] with x hx sign
    exact ⟨(hx sign p le_rfl).1, (hx sign p le_rfl).2.2.1⟩
  have hunder : ∀ᶠ x in lf, ∀ sign (j : Fin m), j ≤ p →
      ((S₂.family.test x.1).geometry.room sign j).good x.2 < ((S₁.family.test x.1).geometry.room sign j).side x.2 ∧
      ((S₁.family.test x.1).geometry.room sign j).good x.2 < ((S₂.family.test x.1).geometry.room sign j).side x.2 := by
    filter_upwards [data] with x hx sign j hj
    have h := hx sign j hj
    have hv := rooms x.1 sign j x.2 hj h.2.1 h.2.2.1
    have hc := h.2.2.2
    rwa [hv.1, hv.2.2] at hc
  have hclear := Clear.uniform_collar_clears S₂.family hl (fun q => (S₁.family.test q).geometry)
    (fun q => (same q).2.1.symm) p S₁.family.geometry_error S₁.family.geometry_bound
    (fun q => (S₁.controls.side_weight_bound q).trans (le_max_left _ S₂.controls.sideWeight))
    (fun q => (S₂.controls.side_weight_bound q).trans (le_max_right S₁.controls.sideWeight _))
    S₁.family.polylog_bound
    (fun q u hu => S₁.family.geometry_error_bound q u
      ((S₁.family.test q).cut_lt_of_commonStart_lt hu).le) hεlow hεG epsilon hstart hC.le
      (hsens.filter_mono hl) hunder hεA
  have hselected : ∀ᶠ x in lf, ∀ sign,
      ((Z x.1).selected.geometry.room sign p).start < x.2 ∧
      ((Z x.1).selected.geometry.room sign p).good x.2 + ((Z x.1).selected.geometry.room sign p).collarWidth x.2 ≤
        ((S₂.family.test x.1).geometry.room sign p).good x.2 - ((S₂.family.test x.1).geometry.room sign p).collarWidth x.2 ∧
      ((S₂.family.test x.1).geometry.room sign p).good x.2 + ((S₂.family.test x.1).geometry.room sign p).collarWidth x.2 <
        ((Z x.1).selected.geometry.room sign p).side x.2 := by
    filter_upwards [data, hclear] with x hd hc sign
    have h := hd sign p le_rfl
    have hr := rooms x.1 sign p x.2 le_rfl h.2.1 h.2.2.1
    refine ⟨h.2.1, ?_⟩
    rw [hr.1, hr.2.1, hr.2.2]
    exact hc sign
  exact hselected

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
