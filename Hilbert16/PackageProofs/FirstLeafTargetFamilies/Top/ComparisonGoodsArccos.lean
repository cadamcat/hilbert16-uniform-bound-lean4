import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsPhases
/-!
# Quantitative separation of inverse cosines

Source: 02-flags.tex:581–597,672–690; 03-separation.tex:1080–1092.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Goods
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {P : FreePath F}

theorem ec_arccos_sub_ge {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    y - x ≤ Real.arccos x - Real.arccos y := by
  have hy0 : 0 ≤ y := hx.trans hxy
  have hx1 : x ≤ 1 := hxy.trans hy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  have hax : Real.arccos y < Real.arccos x := by
    by_contra hle
    have hangle : Real.arccos x ≤ Real.arccos y := le_of_not_gt hle
    have hcosle : Real.cos (Real.arccos y) ≤ Real.cos (Real.arccos x) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (x := Real.arccos x) (y := Real.arccos y)
        (Real.arccos_nonneg x) (Real.arccos_le_pi y) hangle
    rw [Real.cos_arccos (by linarith) hy, Real.cos_arccos (by linarith) hx1] at hcosle
    exact hlt.not_ge hcosle
  have hcont : ContinuousOn Real.cos (Icc (Real.arccos y) (Real.arccos x)) :=
    Real.continuous_cos.continuousOn
  have hdiff : DifferentiableOn ℝ Real.cos (Ioo (Real.arccos y) (Real.arccos x)) :=
    fun t _ => (Real.hasDerivAt_cos t).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope Real.cos hax hcont hdiff
  have hcosx : Real.cos (Real.arccos x) = x := Real.cos_arccos (by linarith) hx1
  have hcosy : Real.cos (Real.arccos y) = y := Real.cos_arccos (by linarith) hy
  have hderiv : deriv Real.cos c = -Real.sin c := (Real.hasDerivAt_cos c).deriv
  have hdiv : (x - y) / (Real.arccos x - Real.arccos y) = -Real.sin c := by
    calc (x - y) / (Real.arccos x - Real.arccos y)
        = (Real.cos (Real.arccos x) - Real.cos (Real.arccos y)) /
            (Real.arccos x - Real.arccos y) := by rw [hcosx, hcosy]
      _ = deriv Real.cos c := hslope.symm
      _ = -Real.sin c := hderiv
  have hc0 : 0 < c := by
    have := hc.1
    have := Real.arccos_nonneg y
    linarith
  have hcpi : c < Real.pi := by
    have := hc.2
    have := Real.arccos_le_pi x
    linarith
  have hsinpos : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi hc0 hcpi
  have hspan : 0 < Real.arccos x - Real.arccos y := sub_pos.mpr hax
  have hmul : x - y = -Real.sin c * (Real.arccos x - Real.arccos y) := by
    rw [← hdiv, div_mul_cancel₀ _ hspan.ne']
  have hsinle : Real.sin c ≤ 1 := Real.sin_le_one c
  nlinarith

end Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Goods
