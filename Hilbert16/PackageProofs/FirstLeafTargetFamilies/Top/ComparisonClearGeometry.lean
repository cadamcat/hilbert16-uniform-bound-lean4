import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsPhases
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsRooms
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsUniform
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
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

/-- A foreign good contour lies in this room when all preceding goods have
crossed and the current foreign good lies below this side. -/
theorem foreign_good_domain {P1 : FreePath F} (Ha : AngularGeometry P) (Hb : AngularGeometry P1)
    {sign : Bool} {j : Fin m} {u : ℝ}
    (hstarta : (Ha.room sign j).start < u) (hstartb : (Hb.room sign j).start < u)
    (hprev : ∀ i, i < j → (Ha.room sign i).good u < (Hb.room sign i).side u)
    (hcross : (Hb.room sign j).good u < (Ha.room sign j).side u) :
    atHeight sign u ((Hb.room sign j).good u) ∈ (Ha.room sign j).domain := by
  have hcommona : Ha.commonStart < u := by rwa [Ha.common_start] at hstarta
  have hcommonb : Hb.commonStart < u := by rwa [Hb.common_start] at hstartb
  refine (ec_atHeight_mem_band_iff _ _ _).mpr
    ⟨hstarta, ?_, hcross.trans (ec_side_lt_upper _ hstarta)⟩
  by_cases hj0 : j.val = 0
  · have hray := Ha.root_ray j hj0 sign u hstarta
    have hmem0 : atHeight sign u 0 ∈ (Ha.room sign j).domain := by
      simpa [atHeight] using hray
    have hlow := ((ec_atHeight_mem_band_iff _ _ _).mp hmem0).2.1
    have hgoodpos := ((Hb.room sign j).collar_small u hstartb).1
    linarith
  · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
    let i : Fin m := ⟨j.val - 1, by omega⟩
    have hival : i.val = j.val - 1 := rfl
    have hij : i < j := by change i.val < j.val; omega
    have hi_next : i.val + 1 < m := by omega
    have hidx : (⟨i.val + 1, hi_next⟩ : Fin m) = j :=
      Fin.ext (by change i.val + 1 = j.val; omega)
    have hlow := Ha.entering_boundary sign j hjpos u hcommona
    change (Ha.room sign j).lower u =
      (Ha.room sign i).good u - (Ha.room sign i).collarWidth u at hlow
    have hcon := Hb.contours_nested sign i hi_next u hcommonb
    rw [hidx] at hcon
    have hsi : (Hb.room sign i).start < u := by rw [Hb.common_start]; exact hcommonb
    have hai : (Ha.room sign i).start < u := by rw [Ha.common_start]; exact hcommona
    have hcw := (Ha.room sign i).collar_positive u hai
    have hsw := (Hb.room sign i).side_positive u hsi
    have hcw' := (Hb.room sign j).collar_positive u hstartb
    have hprev' := hprev i hij
    rw [hlow]
    linarith

end Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Clear
