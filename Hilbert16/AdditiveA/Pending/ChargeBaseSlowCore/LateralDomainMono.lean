import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveExtendedPolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
/-! # The lateral domains shrink as the inner modulus grows -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The extended polygon of a larger inner modulus lies in that of a smaller one, and so does the inner room.
Proof sketch: `additivePolygon`: only the obstacle condition `obstacle * q - tilt |re| < ±im` involves `q`, and it is monotone
(`obstacle_positive`); the vertex disks do not involve `q` (`additiveExtendedPolygon`). Source: `06-additive.tex:193–213`. -/
theorem lateralDomain_mono (G : AdditiveLateralGeometry) (upper : Bool) {q₁ q₂ R₀ : ℝ} (hq : q₁ ≤ q₂) :
    G.domain upper q₂ R₀ ⊆ G.domain upper q₁ R₀ ∧
      additivePolygon G.factor G.slope G.obstacle G.tilt q₂ R₀ upper ⊆
        additivePolygon G.factor G.slope G.obstacle G.tilt q₁ R₀ upper := by
  have hpoly : additivePolygon G.factor G.slope G.obstacle G.tilt q₂ R₀ upper ⊆
      additivePolygon G.factor G.slope G.obstacle G.tilt q₁ R₀ upper := by
    intro w hw
    unfold additivePolygon at hw ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hw
    have hmul : G.obstacle * q₁ ≤ G.obstacle * q₂ :=
      mul_le_mul_of_nonneg_left hq G.obstacle_positive.le
    exact ⟨h1, h2, h3, by linarith⟩
  refine ⟨?_, hpoly⟩
  intro w hw
  unfold AdditiveLateralGeometry.domain additiveExtendedPolygon at hw ⊢
  rcases hw with (hw | hw) | hw
  · exact Or.inl (Or.inl (hpoly hw))
  · exact Or.inl (Or.inr hw)
  · exact Or.inr hw

end Hilbert16.AdditiveA
