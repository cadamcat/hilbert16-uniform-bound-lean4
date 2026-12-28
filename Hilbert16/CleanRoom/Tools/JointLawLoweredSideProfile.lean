import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Tools.JointLawContinuousShiftedSide
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideAtGoodContour
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideContinuous
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideInwardBarrier
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideInwardBuffer
import Hilbert16.CleanRoom.Tools.JointLawRaisedSidePhase
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideRooms
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideSlope
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideWidth
import Hilbert16.CleanRoom.Tools.JointLawShiftedSideBuffer
import Hilbert16.CleanRoom.Tools.JointLawSideBarrierAtPaidSide
import Hilbert16.FlagContours.Band
import Hilbert16.FlagContours.Slice
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsRooms
/-! # The angular profile selected at a smaller side power -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FlagContours Set
open Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Goods
open scoped BigOperators

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The numerical payments on an original band before selecting the
side with its new power. The comparison of later scales is read
throughout the original room at the same real coordinate.
Source: 02-flags.tex:581–630,659–697; 03-separation.tex:43–54,91–112. -/
structure LoweredSideControls (G : AngularGeometry P) (sign : Bool) (j : Fin m) (w c K ratio u : ℝ) : Prop where
  logarithm : Real.exp 6 + 11 ≤ P.referenceLog j u
  error : G.error.value u ≤ 1 / 100
  cosine : G.epsilon j / P.rate j u ≤ 1 / 2
  goodLater : w * m * G.error.value u ≤ G.epsilon j / 8
  goodCorrection : 32 * Real.exp 1 * P.rate j u ≤ G.epsilon j * (P.referenceLog j u) ^ 2
  goodResidue : G.error.value u ≤ G.epsilon j / 8 * P.joinCost j u
  bufferResidue : G.error.value u ≤ P.scale j u / (c * Real.rpow (P.referenceLog j u) (K + 1))
  later : ∀ t, atHeight sign u t ∈ (G.room sign j).domain → ∀ l, j < l →
    Real.exp (rl (G.determination sign j) sign l u t) ≤ ratio * Real.exp (rl (G.determination sign j) sign j u t)

set_option maxHeartbeats 2000000 in
/-- The actual new contours are selected together at the prescribed
smaller power. Their barriers retain the earlier approximation error,
and the original angle and logarithm functions remain in the profile.
Source: 02-flags.tex:581–630,659–697; 03-separation.tex:43–54,91–112,142–147. -/
theorem loweredSideProfile (G : AngularGeometry P) {start w c K ratio : ℝ}
    (startSafe : G.commonStart ≤ start) (weight : G.sideWeight ≤ w) (low : 2 ≤ K) (power : K ≤ G.sidePower)
    (ratioPositive : 0 ≤ ratio) (smallRatio : w * m * ratio ≤ 1 / 32)
    (constant : 512 ≤ c) (clearanceConstant : 96 * Real.exp 1 ≤ c)
    (numerical : ∀ sign j u, start < u → LoweredSideControls G sign j w c K ratio u) :
    Nonempty (PaidInwardSideFamily G (start + 1) w c K) := by
  let shifted (sign : Bool) (j : Fin m) (u t : ℝ) := (shiftedSideBarrier G sign j w K (atHeight sign u t)).re
  have high := power.trans G.sidePower_upper
  have wNonnegative := G.sideWeight_positive.le.trans weight
  have past sign j u (late : start < u) : (G.room sign j).start < u :=
    ((G.common_start sign j).trans_le startSafe).trans_lt late
  have large (sign : Bool) (j : Fin m) (u : ℝ) (late : start < u) : 11 ≤ P.referenceLog j u := by
    linarith [(numerical sign j u late).logarithm, Real.exp_pos 6]
  have residue sign j u (late : start < u) :
      ((G.determination sign j).barrier j G.sideWeight G.sidePower
        (atHeight sign u ((G.room sign j).side u))).re ≤ G.error.value u := by
    have h := (Complex.abs_re_le_norm _).trans (G.side_approximation sign j _
      (ec_side_height_mem_band (G.room sign j) (past sign j u late)))
    rw [Complex.sub_re, G.side_equation sign j u (past sign j u late), zero_sub, abs_neg, atHeight_re] at h
    exact (abs_le.mp h).2
  have good sign j u (late : start < u) :
      G.epsilon j / 8 * P.joinCost j u ≤ shifted sign j u ((G.room sign j).good u) := by
    have N := numerical sign j u late
    have h := raisedSide_good_barrier_lower_at_power G sign j u w K low (past sign j u late) wNonnegative
      (by linarith [N.error]) (by linarith [large sign j u late]) N.goodLater N.goodCorrection
    dsimp [shifted, shiftedSideBarrier]
    simp only [Complex.sub_re, Complex.ofReal_re, atHeight_re]
    linarith only [h, N.goodResidue, residue sign j u late]
  have side sign j u (late : start < u) : shifted sign j u ((G.room sign j).side u) ≤ 0 := by
    let B := G.room sign j
    have started := past sign j u late
    have N := numerical sign j u late
    have inside := ec_side_height_mem_band B started
    have ref := G.angular_real sign j j (atHeight sign u (B.side u)) le_rfl inside
    rw [atHeight_re] at ref
    have signed : 0 ≤ B.side u := by
      linarith [(B.collar_small u started).1, (B.ordered u started).2.1,
        B.collar_positive u started, B.side_positive u started]
    have lower : -(1 / P.rate j u) ≤ B.side u :=
      (neg_nonpos.mpr (one_div_pos.mpr (G.rates_positive sign j u started)).le).trans signed
    exact shiftedSideBarrier_nonpos_at_paidSide G sign j w K u started weight low power
      (by linarith [(abs_le.mp ref).1, N.logarithm, N.error, Real.exp_pos 6])
      (by linarith [(abs_le.mp ref).1, N.logarithm, N.error]) (inwardSide_abs_phase G inside N.error lower)
  have derivative sign j u (late : start < u) t (inside : atHeight sign u t ∈ (G.room sign j).domain)
      (sine : 1 / 2 ≤ Real.sin (th (G.determination sign j) sign j u t)) :
      ∃ d, HasDerivAt (shifted sign j u) d t ∧ d < 0 ∧ -(3 * Real.exp (P.referenceLog j u + 1) * P.rate j u) ≤ d := by
    let L := G.determination sign j
    have N := numerical sign j u late
    have started := past sign j u late
    have rate := G.rates_positive sign j u started
    obtain ⟨d, df, lower, upper⟩ := raisedSide_barrier_derivative_bounds_at_power G low high
      started wNonnegative ratioPositive smallRatio N.error (large sign j u late) inside sine (N.later t inside)
    have ref := (abs_le.mp (G.angular_real sign j j (atHeight sign u t) le_rfl inside)).2
    rw [atHeight_re] at ref
    have expBound : Real.exp (rl L sign j u t) ≤ Real.exp (P.referenceLog j u + 1) := by
      apply Real.exp_le_exp.mpr
      change (L.logarithm j (atHeight sign u t)).re ≤ _
      linarith [N.error]
    have positive := mul_pos (Real.exp_pos (rl L sign j u t)) rate
    have bound := mul_le_mul_of_nonneg_right expBound rate.le
    exact ⟨d, shiftedSideBarrier_hasDerivAt G sign j w K u t d df, by linarith only [upper, positive],
      by linarith only [lower, bound]⟩
  have onSegment sign j u (late : start < u) t (included : t ∈ Icc ((G.room sign j).good u) ((G.room sign j).side u)) :=
    derivative sign j u late t (goodSideSegment_inside G sign j u (past sign j u late) included)
      ((raisedSide_phase_on_goodSide G sign j u (past sign j u late) (by linarith [(numerical sign j u late).error])
        (numerical sign j u late).cosine t included).2)
  have continuousSelection sign j := exists_continuous_shiftedSide G sign j w K start
    ((G.common_start sign j).trans_le startSafe) (fun u late => by linarith [(numerical sign j u late).error])
    (fun u late => (mul_pos (by linarith [G.epsilon_positive j])
      (div_pos (Real.exp_pos _) (G.rates_positive sign j u (past sign j u late)))).trans_le (good sign j u late))
    (side sign j) (by
      intro u late
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      · intro t ht
        exact ((onSegment sign j u late t ht).choose_spec.1).continuousAt.continuousWithinAt
      · intro t ht
        obtain ⟨d, df, negative, _⟩ := onSegment sign j u late t (interior_subset ht)
        rwa [df.deriv])
  choose height continuous zeros using continuousSelection
  have positive sign j u t (after : start + 1 ≤ u)
      (inside : atHeight sign u t ∈ (G.room sign j).domain)
      (lower : -(1 / P.rate j u) ≤ t) (below : t < height sign j u) :
      0 < (shiftedSideBarrier G sign j w K (atHeight sign u t)).re := by
    have late := (lt_add_one start).trans_le after
    let L := G.determination sign j
    have N := numerical sign j u late
    have h := (zeros sign j u after).1
    have sideInside := goodSideSegment_inside G sign j u (past sign j u late) ⟨h.1.le, h.2⟩
    let shift := (L.barrier j G.sideWeight G.sidePower (atHeight sign u ((G.room sign j).side u))).re
    have later : w * (∑ l ∈ Finset.univ.filter (j < ·), (L.scale l (atHeight sign u t)).re) ≤
        Real.exp (rl L sign j u t) / 32 := by
      let E := Real.exp (rl L sign j u t)
      let terms := Finset.univ.filter (j < ·)
      have count : (terms.card : ℝ) ≤ m := by
        have hcard := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (j < ·)
        rw [Finset.card_univ, Fintype.card_fin] at hcard
        exact_mod_cast hcard
      calc
        _ ≤ w * ∑ _l ∈ terms, ratio * E := by
          apply mul_le_mul_of_nonneg_left _ wNonnegative
          apply Finset.sum_le_sum
          intro l hl
          rw [scale_re_eq]
          exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)).trans (N.later t inside l (Finset.mem_filter.mp hl).2)
        _ = (w * (terms.card : ℝ) * ratio) * E := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (1 / 32) * E := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left count wNonnegative) ratioPositive).trans smallRatio
        _ = _ := by ring
    have d v (inRoom : atHeight sign u v ∈ (G.room sign j).domain)
        (sine : 1 / 2 ≤ Real.sin (th (G.determination sign j) sign j u v)) :
        ∃ d, HasDerivAt (fun x => (L.barrier j w K (atHeight sign u x)).re - shift) d v ∧ d < 0 := by
      obtain ⟨d, df, negative, _⟩ := derivative sign j u late v inRoom sine
      refine ⟨d, ?_, negative⟩
      simpa only [shifted, shiftedSideBarrier, Complex.sub_re, Complex.ofReal_re, atHeight_re, shift, L] using df
    have root : (L.barrier j w K (atHeight sign u (height sign j u))).re - shift = 0 := by
      simpa only [shiftedSideBarrier, Complex.sub_re, Complex.ofReal_re, atHeight_re, shift, L] using (zeros sign j u after).2
    simpa only [shiftedSideBarrier, Complex.sub_re, Complex.ofReal_re, atHeight_re, shift, L] using
      raisedSide_barrier_positive_inward_at_power G low (residue sign j u late) inside sideInside below lower
        N.error (large sign j u late) later root d
  refine ⟨⟨height, continuous, fun sign j u after => (zeros sign j u after).1.2, ?_,
    fun sign j => shiftedSideBarrier G sign j w K, ?_, ?_, positive, ?_⟩⟩
  · intro sign j u after
    right
    have late := (lt_add_one start).trans_le after
    obtain ⟨ht, zero⟩ := zeros sign j u after
    have clear := side_clearance_of_margin G sign j u (height sign j u) (G.epsilon j / 8) (shifted sign j u)
      (past sign j u late) ht.1.le (good sign j u late) zero (by
        intro t ht'
        obtain ⟨d, df, _, bound⟩ := onSegment sign j u late t ⟨ht'.1, ht'.2.trans ht.2⟩
        exact ⟨d, df, bound⟩)
    apply le_trans _ clear
    have speed := G.rates_positive sign j u (past sign j u late)
    have eps := G.epsilon_positive j
    have cPos : 0 < c := by linarith
    rw [← mul_div_assoc, div_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right clearanceConstant (mul_nonneg eps.le (sq_nonneg (P.rate j u)))]
  · exact fun sign j u after => (zeros sign j u after).2
  · exact fun sign j z _ inside => shiftedSideBarrier_approximation G sign j w K z inside.1
  · intro sign j z after inside lower below
    have late := (lt_add_one start).trans_le after
    have N := numerical sign j z.re late
    have phase := inwardSide_abs_phase G (sign := sign) (j := j) (u := z.re)
      (by simpa only [atHeight_signedHeight] using inside) N.error lower
    have nonnegative : 0 ≤ (shiftedSideBarrier G sign j w K z).re := by
      rcases below.lt_or_eq with strict | eq
      · have h := positive sign j z.re (signedHeight sign z) after
          (by simpa only [atHeight_signedHeight] using inside) lower strict
        simpa only [atHeight_signedHeight] using h.le
      · have zero := (zeros sign j z.re after).2
        rw [← eq, atHeight_signedHeight] at zero
        exact zero.ge
    exact shiftedSide_pays_buffer G low high inside (large sign j z.re late) N.error
      (by simpa only [atHeight_signedHeight] using phase) constant nonnegative N.bufferResidue

#print axioms loweredSideProfile

end Hilbert16.CleanRoom.JointGrowth
