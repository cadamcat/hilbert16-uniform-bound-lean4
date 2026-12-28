import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonClearPoint
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsPhases
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsRooms
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsUniform
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonLogRates
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonSideCosine
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonTails
/-!
# One family threshold for complete collar clearance

Source: 02-flags.tex:581–597,672–690; 03-separation.tex:1080–1092.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Clear
open Set Filter Hilbert16.Blueprint
open Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Goods
open scoped Topology
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {P : FreePath F}

theorem uniform_collar_clears {R : PacketRequest m n k b} (A : ControlledPacketTests F b R ℕ)
    {lf : Filter (ℕ × ℝ)} (hl : lf ≤ readyFilter A)
    {P1 : ℕ → FreePath F} (G1 : ∀ q, AngularGeometry (P1 q))
    (hlog : ∀ q, (P1 q).referenceLog = (A.test q).path.referenceLog) (p : Fin m)
    {K W εlow : ℝ} {N : ℕ} (e : VanishingModulus) (hK : ∀ q, (G1 q).constant ≤ K)
    (hW : ∀ q, (G1 q).sideWeight ≤ W) (hWA : ∀ q, (A.test q).geometry.sideWeight ≤ W)
    (hN : ∀ q, (G1 q).polylogPower ≤ N) (he : ∀ q u, (G1 q).commonStart < u → (G1 q).error.value u ≤ e.value u)
    (hεlow : 0 < εlow) (hεG : ∀ q, εlow ≤ (G1 q).epsilon p)
    (heps : ∀ q, 2 * (A.test q).geometry.epsilon p ≤ (G1 q).epsilon p)
    (hstart : ∀ᶠ x in lf, ∀ sign,
      ((A.test x.1).geometry.room sign p).start < x.2 ∧ ((G1 x.1).room sign p).start < x.2)
    {Csens : ℝ} (hC : 0 ≤ Csens)
    (hsens : ∀ᶠ x in lf, ∀ sign (j' l : Fin m) z, j' ≤ l →
      z ∈ ((A.test x.1).geometry.room sign j').domain → z ∈ ((G1 x.1).room sign j').domain →
      |z.im| ≤ 1 → z.re = x.2 →
      ‖((G1 x.1).determination sign j').logarithm l z -
          ((A.test x.1).geometry.determination sign j').logarithm l z‖ ≤
        Csens * (A.test x.1).path.rate l x.2 * |z.im| ^ 3)
    (hunder : ∀ᶠ x in lf, ∀ sign (i : Fin m), i ≤ p →
      ((A.test x.1).geometry.room sign i).good x.2 < ((G1 x.1).room sign i).side x.2 ∧
        ((G1 x.1).room sign i).good x.2 < ((A.test x.1).geometry.room sign i).side x.2)
    (hεA : ∀ q, εlow ≤ (A.test q).geometry.epsilon p) :
    ∀ᶠ x in lf, ∀ sign,
      ((G1 x.1).room sign p).good x.2 + ((G1 x.1).room sign p).collarWidth x.2 ≤
          ((A.test x.1).geometry.room sign p).good x.2 -
            ((A.test x.1).geometry.room sign p).collarWidth x.2 ∧
        ((A.test x.1).geometry.room sign p).good x.2 +
            ((A.test x.1).geometry.room sign p).collarWidth x.2 <
          ((G1 x.1).room sign p).side x.2 := by
  classical
  let K0 := max A.commonBound K
  have hK0pos : 0 < K0 := lt_of_lt_of_le A.commonBound_positive (le_max_left _ _)
  let E := Csens * K0 ^ 3
  have hEnonneg : 0 ≤ E := mul_nonneg hC (pow_nonneg hK0pos.le 3)
  let T := max (max K0 (1 : ℝ))
    (max (4 * E / εlow) (104 * E / (11 * εlow)))
  have hrateLarge : ∀ᶠ x in lf, T ≤ (A.test x.1).path.rate p x.2 :=
    (Goods.readyFilter_speed_ge A p T).filter_mono hl
  have herr : ∀ᶠ x in lf,
      (A.test x.1).geometry.error.value x.2 < 1 / 25 ∧
        (G1 x.1).error.value x.2 < 1 / 25 := by
    have hA := ulog_readyFilter_of_atTop A
      (A.geometry_error.tends_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 25)))
    have hG := ulog_readyFilter_of_atTop A
      (e.tends_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 25)))
    filter_upwards [hA.filter_mono hl, hG.filter_mono hl, hstart] with x hA hG hst
    have hpath : (A.test x.1).path.start < x.2 := by
      refine lt_of_le_of_lt (A.test x.1).geometry.path_start ?_
      rw [← (A.test x.1).geometry.common_start true p]
      exact (hst true).1
    exact ⟨lt_of_le_of_lt (A.geometry_error_bound x.1 x.2
        ((A.test x.1).cut_lt_of_commonStart_lt (by
          rw [← (A.test x.1).geometry.common_start true p]; exact (hst true).1)).le) (hA hpath),
      lt_of_le_of_lt (he x.1 x.2 (by
        rw [← (G1 x.1).common_start true p]; exact (hst true).2)) (hG hpath)⟩
  have hη := Side.uniform_side_rate_cos A G1 hlog e hK hW hN he
    (δ := εlow / 4) (by positivity)
  have hηevent : ∀ᶠ x in lf, ∀ sign (j : Fin m),
      ((G1 x.1).room sign j).start < x.2 →
        (P1 x.1).rate j x.2 * Real.cos (ecPhase (G1 x.1) sign j j x.2
          (((G1 x.1).room sign j).side x.2)) ≤ εlow / 4 := by
    filter_upwards [hη.filter_mono hl] with x hηx sign j hj
    simpa [ecPhase] using hηx sign j hj
  filter_upwards [hunder, herr, hrateLarge, hηevent, hstart, hsens]
    with x hcross herru hΛp hηu hst hsensx
  rcases x with ⟨q, u⟩
  let P : FreePath F := (A.test q).path
  let Gnew : AngularGeometry P := (A.test q).geometry
  let Gold : AngularGeometry (P1 q) := G1 q
  have hrate : ∀ i v, P.rate i v = (P1 q).rate i v := by
    intro i v
    simp only [FreePath.rate]
    rw [hlog q]
  have hKnew : Gnew.constant ≤ K0 := (A.geometry_bound q).trans (le_max_left _ _)
  have hKold : Gold.constant ≤ K0 := (hK q).trans (le_max_right _ _)
  have hεNlow : εlow ≤ Gnew.epsilon p := hεA q
  have hεOlow : εlow ≤ Gold.epsilon p := hεG q
  have hepsq : 2 * Gnew.epsilon p ≤ Gold.epsilon p := heps q
  have hclose : ∀ sign v, atHeight sign u v ∈ (Gnew.room sign p).domain →
      atHeight sign u v ∈ (Gold.room sign p).domain → |v| ≤ 1 →
      |ecPhase Gnew sign p p u v - ecPhase Gold sign p p u v| ≤ Csens * P.rate p u * |v| ^ 3 := by
    intro sign v hmN hmO hv
    have hlogs := hsensx sign p p (atHeight sign u v) le_rfl hmN hmO
      (by rw [abs_im_atHeight]; exact hv) (ec_atHeight_re sign u v)
    rw [abs_im_atHeight, norm_sub_rev] at hlogs
    exact (phase_distance_le Gnew Gold sign p p u v).trans hlogs
  intro sign
  exact collar_clears_at_point Gnew Gold hrate hK0pos hC hεlow hKnew hKold
    hεNlow hεOlow hepsq (hst sign).1 (hst sign).2 herru.2.le (hcross sign)
    (hclose sign) hΛp (hηu sign p (hst sign).2)

end Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Clear
