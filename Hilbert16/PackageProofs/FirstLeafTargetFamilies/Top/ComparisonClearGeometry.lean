import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsArccos
/-!
# Foreign good contours and phase-to-height bounds

Source: 02-flags.tex:581–597,672–690; 03-separation.tex:1080–1092.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Clear
open Set Filter Hilbert16.Blueprint
open Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Goods
open scoped Topology
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {P : FreePath F}

theorem ec_phase_deriv_le (geometry : AngularGeometry P) {sign : Bool}
    {j l : Fin m} {u v : ℝ} (hv : atHeight sign u v ∈ (geometry.room sign j).domain)
    (hjl : j ≤ l) :
    deriv (ecPhase geometry sign j l u) v ≤
      (1 + geometry.error.value u) * P.rate l u := by
  rw [(ec_hasDerivAt_phase geometry (l := l) hv).deriv]
  have hspeed := geometry.angular_speed sign j l (atHeight sign u v) hjl hv
  rw [ec_atHeight_re] at hspeed
  have hstart : (geometry.room sign l).start < u := by
    have hu : (geometry.room sign j).start < u := by simpa [ec_atHeight_re] using hv.1
    rwa [geometry.common_start] at hu ⊢
  have hpos := (geometry.rates_positive sign l u hstart).le
  have herr := geometry.error.nonnegative u
  have := (abs_le.mp hspeed).2
  nlinarith

theorem ec_height_of_phase (geometry : AngularGeometry P) {sign : Bool}
    {j : Fin m} {u a b : ℝ} (hu : (geometry.room sign j).start < u)
    (ha : (geometry.room sign j).lower u < a) (hb : b < (geometry.room sign j).upper u)
    (hab : a ≤ b) :
    ecPhase geometry sign j j u b - ecPhase geometry sign j j u a ≤
      (1 + geometry.error.value u) * P.rate j u * (b - a) := by
  set f := ecPhase geometry sign j j u
  have hroom : ∀ t ∈ Icc a b, atHeight sign u t ∈ (geometry.room sign j).domain := by
    intro t ht
    exact (ec_atHeight_mem_band_iff _ _ _).mpr ⟨hu, ha.trans_le ht.1, ht.2.trans_lt hb⟩
  have hcont : ContinuousOn f (Icc a b) := fun t ht =>
    (ec_hasDerivAt_phase geometry (l := j) (hroom t ht)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Icc a b)) := fun t ht =>
    (ec_hasDerivAt_phase geometry (l := j)
      (hroom t (interior_subset ht))).differentiableAt.differentiableWithinAt
  have hderiv : ∀ t ∈ interior (Icc a b), deriv f t ≤
      (1 + geometry.error.value u) * P.rate j u := fun t ht =>
    ec_phase_deriv_le geometry (hroom t (interior_subset ht)) le_rfl
  simpa [f, mul_assoc] using
    (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hcont hdiff hderiv a
      (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) hab

end Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Clear
