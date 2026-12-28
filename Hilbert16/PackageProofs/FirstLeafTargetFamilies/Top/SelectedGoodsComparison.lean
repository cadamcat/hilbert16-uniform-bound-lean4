import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonBackgrounds
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsUniform
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonLogSensitivity
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonTails
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SelectedContourStarts
/-!
# Crossed good contours on the actual selected earlier geometry

Common estimates are applied to the original controlled contour families.
Their common starts and retained contour values transfer the conclusion
to the actual selected earlier rooms.
Source: 02-flags.tex:581–597,672–690,735–760; 03-separation.tex:1080–1092,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint CollarComparison
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- The original families give uniform crossed good-side comparisons on
all retained bands, including their selected earlier narrowing. -/
theorem leaf_selected_goods_under_sides {R₁ R₂ : PacketRequest m n k b} {p : Fin m} {ell : Space m}
    (S₁ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₁)
    (S₂ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₂)
    (parent : ℕ → SelectedCoupledPrefix D.pathSupply p ell) {a : ℝ}
    (Z : ∀ q, EarlierChildUpgrade (parent q) a)
    (same : ∀ q, SamePacketPath (S₂.family.test q) (S₁.family.test q))
    (order₁ : 2 ≤ R₁.taylorOrder) (order₂ : 2 ≤ R₂.taylorOrder)
    {lf : Filter (ℕ × ℝ)} (hl : lf ≤ readyFilter S₂.family)
    (starts : ∀ᶠ x in lf, ∀ sign (j : Fin m),
      ((S₂.family.test x.1).geometry.room sign j).start < x.2 ∧
      ((Z x.1).selected.geometry.room sign j).start < x.2 ∧
      ((S₁.family.test x.1).geometry.room sign j).start < x.2)
    (rooms : ∀ q sign j u, j ≤ p → ((Z q).selected.geometry.room sign j).start < u →
      ((S₁.family.test q).geometry.room sign j).start < u →
      ((Z q).selected.geometry.room sign j).good u = ((S₁.family.test q).geometry.room sign j).good u ∧
      ((Z q).selected.geometry.room sign j).side u = ((S₁.family.test q).geometry.room sign j).side u) :
    ∀ᶠ x in lf, ∀ sign (j : Fin m), j ≤ p →
      ((S₂.family.test x.1).geometry.room sign j).start < x.2 ∧
      ((Z x.1).selected.geometry.room sign j).start < x.2 ∧
      ((S₁.family.test x.1).geometry.room sign j).start < x.2 ∧
      ((S₂.family.test x.1).geometry.room sign j).good x.2 < ((Z x.1).selected.geometry.room sign j).side x.2 ∧
      ((Z x.1).selected.geometry.room sign j).good x.2 < ((S₂.family.test x.1).geometry.room sign j).side x.2 := by
  classical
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
  obtain ⟨Csens, hC, hsens⟩ := uniform_log_sensitivity S₂.family
    (fun q => (S₁.family.test q).geometry) (fun q => (same q).1) (fun q => (same q).2.1)
    hL hdiff (fun q i u hu => abs_deriv_background S₂.family q p.pos i hu)
    S₁.family.geometry_error S₁.family.geometry_bound S₁.family.polylog_bound
    (fun q u hu => S₁.family.geometry_error_bound q u
      ((S₁.family.test q).cut_lt_of_commonStart_lt hu).le)
  let εlow : ℝ := (Finset.univ : Finset (Fin m)).inf' ⟨p, Finset.mem_univ p⟩
    (fun j => min (S₁.controls.epsilon j) (S₂.controls.epsilon j))
  have hεlow : 0 < εlow :=
    (Finset.lt_inf'_iff _).mpr (fun j _ => lt_min (S₁.controls.epsilon_positive j) (S₂.controls.epsilon_positive j))
  have hε₁ : ∀ q (i : Fin m), i ≤ p → εlow ≤ (S₁.family.test q).geometry.epsilon i := by
    intro q i _
    rw [S₁.controls.epsilon_fixed q i]
    exact (Finset.inf'_le _ (Finset.mem_univ i)).trans (min_le_left _ _)
  have hε₂ : ∀ q (i : Fin m), i ≤ p → εlow ≤ (S₂.family.test q).geometry.epsilon i := by
    intro q i _
    rw [S₂.controls.epsilon_fixed q i]
    exact (Finset.inf'_le _ (Finset.mem_univ i)).trans (min_le_right _ _)
  have hstart : ∀ᶠ x in lf, ∀ sign (i : Fin m), i ≤ p →
      ((S₂.family.test x.1).geometry.room sign i).start < x.2 ∧
      ((S₁.family.test x.1).geometry.room sign i).start < x.2 := by
    filter_upwards [starts] with x hx sign i _
    exact ⟨(hx sign i).1, (hx sign i).2.2⟩
  let W := max S₁.controls.sideWeight S₂.controls.sideWeight
  have hunder : ∀ (j : Fin m), j ≤ p → ∀ᶠ x in lf, ∀ sign,
      ((S₂.family.test x.1).geometry.room sign j).good x.2 < ((S₁.family.test x.1).geometry.room sign j).side x.2 ∧
      ((S₁.family.test x.1).geometry.room sign j).good x.2 < ((S₂.family.test x.1).geometry.room sign j).side x.2 := by
    intro j hj
    apply Goods.uniform_goods_under_sides S₂.family hl (fun q => (S₁.family.test q).geometry)
      (fun q => (same q).2.1.symm) j S₁.family.geometry_error S₁.family.geometry_bound
      (fun q => (S₁.controls.side_weight_bound q).trans (le_max_left _ _))
      (fun q => (S₂.controls.side_weight_bound q).trans (le_max_right _ _))
      S₁.family.polylog_bound
      (fun q u hu => S₁.family.geometry_error_bound q u
        ((S₁.family.test q).cut_lt_of_commonStart_lt hu).le) hεlow
      (fun q i hi => hε₂ q i (hi.trans hj)) (fun q i hi => hε₁ q i (hi.trans hj))
      _ hC.le (hsens.filter_mono hl)
    filter_upwards [hstart] with x hx sign i hi
    exact hx sign i (hi.trans hj)
  have hall : ∀ᶠ x in lf, ∀ j : {j : Fin m // j ≤ p}, ∀ sign,
      ((S₂.family.test x.1).geometry.room sign j).good x.2 < ((S₁.family.test x.1).geometry.room sign j).side x.2 ∧
      ((S₁.family.test x.1).geometry.room sign j).good x.2 < ((S₂.family.test x.1).geometry.room sign j).side x.2 :=
    Filter.eventually_all.mpr (fun j => hunder j.val j.property)
  have hselected : ∀ᶠ x in lf, ∀ sign (j : Fin m), j ≤ p →
      ((S₂.family.test x.1).geometry.room sign j).start < x.2 ∧
      ((Z x.1).selected.geometry.room sign j).start < x.2 ∧
      ((S₁.family.test x.1).geometry.room sign j).start < x.2 ∧
      ((S₂.family.test x.1).geometry.room sign j).good x.2 < ((Z x.1).selected.geometry.room sign j).side x.2 ∧
      ((Z x.1).selected.geometry.room sign j).good x.2 < ((S₂.family.test x.1).geometry.room sign j).side x.2 := by
    filter_upwards [starts, hall] with x hs hu sign j hj
    have hrooms := rooms x.1 sign j x.2 hj (hs sign j).2.1 (hs sign j).2.2
    refine ⟨(hs sign j).1, (hs sign j).2.1, (hs sign j).2.2, ?_⟩
    rw [hrooms.1, hrooms.2]
    exact hu ⟨j, hj⟩ sign
  exact hselected

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
