import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.SourceEnvelope.Top.GoodPhase
/-!
The vertical phase increment on an original band is bounded by the
actual rate times one plus the common error. This controls the loss
above the good contour inside its selected collar.
Source: 03-separation.tex:284–290,647–661.
-/

open Set Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.PackageProofs.WideRectangleUpgrade
open Hilbert16.PackageProofs.SourceEnvelope
variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The vertical phase grows at most at the rate `(1 + error) Λ_l`. -/
theorem signedPhase_increment_le (geometry : AngularGeometry P) {sign : Bool}
    {j l : Fin m} {u : ℝ} (hu : (geometry.room sign j).start < u) (hjl : j ≤ l)
    {t₁ t₂ : ℝ} (h₁ : (geometry.room sign j).lower u < t₁) (h₁₂ : t₁ ≤ t₂)
    (h₂ : t₂ < (geometry.room sign j).upper u) :
    signedPhase geometry sign j l u t₂ - signedPhase geometry sign j l u t₁ ≤
      (1 + geometry.error.value u) * P.rate l u * (t₂ - t₁) := by
  set D := Ioo ((geometry.room sign j).lower u) ((geometry.room sign j).upper u) with hD
  have hderiv (v : ℝ) (hv : v ∈ D) :=
    hasDerivAt_signedPhase geometry (l := l) ((atHeight_mem_band_iff _ _ _).mpr ⟨hu, hv⟩)
  have hint : interior D = D := isOpen_Ioo.interior_eq
  apply (convex_Ioo _ _).image_sub_le_mul_sub_of_deriv_le
  · intro v hv
    exact (hderiv v hv).continuousAt.continuousWithinAt
  · intro v hv
    rw [hint] at hv
    exact (hderiv v hv).differentiableAt.differentiableWithinAt
  · intro v hv
    rw [hint] at hv
    rw [(hderiv v hv).deriv]
    have hspeed := geometry.angular_speed sign j l (atHeight sign u v) hjl
      ((atHeight_mem_band_iff _ _ _).mpr ⟨hu, hv⟩)
    rw [atHeight_re] at hspeed
    have hle := (abs_le.mp hspeed).2
    linarith
  · exact ⟨h₁, h₁₂.trans_lt h₂⟩
  · exact ⟨h₁.trans_le h₁₂, h₂⟩
  · exact h₁₂

end Hilbert16.PackageProofs.WideRectangleUpgrade
