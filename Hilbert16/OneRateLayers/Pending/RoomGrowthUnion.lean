import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
/-!
# Raw growth on whole bands on a union of two label classes
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- Below the side of a band room, the real part of the band's own scale is nonnegative: the
inward buffer bounds it below by a nonnegative sum over the higher scales plus a positive term. -/
private theorem belowSide_scale_re_nonneg (T : PacketTest F n b R) {sign : Bool} {j : Fin m}
    {z : ℂ} (hz : z ∈ (T.geometry.room sign j).belowSide) :
    0 ≤ ((T.geometry.determination sign j).scale j z).re := by
  have hz_dom : z ∈ (T.geometry.room sign j).domain := hz.1
  have hz_side : signedHeight sign z ≤ (T.geometry.room sign j).side z.re := hz.2
  have hsum_nn : 0 ≤ T.geometry.sideWeight *
      ∑ u ∈ Finset.univ.filter (j < ·), ((T.geometry.determination sign j).scale u z).re := by
    refine mul_nonneg T.geometry.sideWeight_positive.le (Finset.sum_nonneg fun u hu => ?_)
    have hju : j ≤ u := (Finset.mem_filter.mp hu).2.le
    have hLu : 1 < T.path.referenceLog u z.re :=
      T.geometry.reference_positive sign j u z.re hz_dom.1
    have hret := T.geometry.retained_buffer sign j u z hju hz_dom
    have hpos : 0 < T.path.scale u z.re / (1 + T.path.referenceLog u z.re) ^ T.geometry.bufferPower :=
      div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
    exact hpos.le.trans hret
  have hinw := T.geometry.inward_buffer sign j z hz_dom hz_side
  have hLj : 1 < T.path.referenceLog j z.re := T.geometry.reference_positive sign j j z.re hz_dom.1
  have hrpow : 0 < Real.rpow (T.path.referenceLog j z.re) (T.geometry.sidePower + 1) :=
    Real.rpow_pos_of_pos (by linarith) _
  have hscale_nn : 0 ≤ T.path.scale j z.re /
      (T.geometry.constant * Real.rpow (T.path.referenceLog j z.re) (T.geometry.sidePower + 1)) :=
    div_nonneg (Real.exp_pos _).le (mul_pos T.geometry.constant_positive hrpow).le
  linarith

/- Proof sketch. As `Pending/RoomGrowthCover.lean`: `K₀ := max K₁ K₂`, thresholds concatenated (`List.mem_append`); for a label in `U` pick the class by `hcover`; monotonicity in the constant from `0 ≤ Re Z_j` on `belowSide` (`inward_buffer`, `retained_buffer` positivity). -/
/-- Growth on two label classes gives growth on every class they cover. -/
theorem rawRoomGrowthOn_of_cover (T : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (T.test i))
    {P Q U : Bool → (j : Fin m) → Space j.val → Prop} (hP : RawRoomGrowthOn T E P)
    (hQ : RawRoomGrowthOn T E Q) (hcover : ∀ sign j α, U sign j α → P sign j α ∨ Q sign j α) :
    RawRoomGrowthOn T E U := by
  obtain ⟨K₁, H₁, hK₁, hH₁_expr, hP_bd⟩ := hP
  obtain ⟨K₂, H₂, hK₂, hH₂_expr, hQ_bd⟩ := hQ
  let H₀ : RateThreshold m := ⟨H₁.comparisons ++ H₂.comparisons⟩
  refine ⟨max K₁ K₂, H₀, le_max_of_le_left hK₁, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he1 | he2
    · exact hH₁_expr e he1
    · exact hH₂_expr e he2
  · intro idx sign j α hα hU w hw z hz admitted hr
    have hr1 : H₁.Ready (T.test idx).path z.re :=
      fun e he => hr e (List.mem_append_left _ he)
    have hr2 : H₂.Ready (T.test idx).path z.re :=
      fun e he => hr e (List.mem_append_right _ he)
    have hre_nn := belowSide_scale_re_nonneg (T.test idx) hz
    rcases hcover sign j α hU with hp | hq
    · exact (hP_bd idx sign j α hα hp w hw z hz admitted hr1).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hre_nn)
    · exact (hQ_bd idx sign j α hα hq w hw z hz admitted hr2).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hre_nn)

end Hilbert16.OneRateLayers
