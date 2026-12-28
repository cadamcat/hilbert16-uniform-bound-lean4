import Hilbert16.Blueprint.FlagCalculus.TargetFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideSlope
import Hilbert16.FlagContours.Slice
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsPhases
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsRooms
/-! # The final barrier drop beyond its working side -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.FlagContours
open Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Goods

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

set_option maxHeartbeats 1500000 in
/-- On the final band's retained room above its working side the
own-scale derivative gives a definite barrier drop. The segment is
within the earlier band and uses its actual determination.
Source: 02-flags.tex:352–364,581–630,659–697;
03-separation.tex:91–112,142–147,191–205. -/
theorem finalBarrierDrop_above_side (G : AngularGeometry P) (sign : Bool) (j : Fin m)
    (final : j.val + 1 = m) (u y : ℝ) (past : (G.room sign j).start < u)
    (error : G.error.value u ≤ 1 / 100) (large : 11 ≤ P.referenceLog j u)
    (goodCos : G.epsilon j / P.rate j u ≤ 1 / 2)
    (above : (G.room sign j).side u ≤ y) (inside : atHeight sign u y ∈ (G.room sign j).domain) :
    ((G.determination sign j).barrier j G.sideWeight G.sidePower (atHeight sign u y)).re ≤
      ((G.determination sign j).barrier j G.sideWeight G.sidePower
        (atHeight sign u ((G.room sign j).side u))).re -
      (Real.exp (P.referenceLog j u - 1) * P.rate j u / 8) * (y - (G.room sign j).side u) := by
  let B := G.room sign j
  let L := G.determination sign j
  let b := B.side u
  let interval := Icc b y
  let f := fun t => ((L.barrier j G.sideWeight G.sidePower (atHeight sign u t)).re)
  let D := Real.exp (P.referenceLog j u - 1) * P.rate j u / 8
  have room (t : ℝ) (ht : t ∈ interval) : atHeight sign u t ∈ B.domain := by
    have atSide := (ec_atHeight_mem_band_iff B u b).mp (ec_side_height_mem_band B past)
    have atEnd := (ec_atHeight_mem_band_iff B u y).mp inside
    exact (ec_atHeight_mem_band_iff B u t).mpr ⟨past, atSide.2.1.trans_le ht.1, ht.2.trans_lt atEnd.2.2⟩
  have derivative (t : ℝ) (ht : t ∈ interval) : ∃ d, HasDerivAt f d t ∧ d ≤ -D := by
    have checked := room t ht
    have small : G.error.value u < 1 := by linarith
    have θGood := G.good_phase sign j u past
    have θle : th L sign j u (B.good u) ≤ th L sign j u t :=
      (ec_phase_strictMonoOn G past (show j ≤ j from le_rfl) small).monotoneOn
        ((ec_atHeight_mem_band_iff B u (B.good u)).mp (ec_good_height_mem_band B past)).2
        ((ec_atHeight_mem_band_iff B u t).mp checked).2
        ((ec_good_lt_side B past).le.trans ht.1)
    have θt : th L sign j u t < Real.pi / 2 := ec_phase_lt_pi_div_two G checked le_rfl small
    have halfCos : Real.cos (th L sign j u (B.good u)) ≤ 1 / 2 := by
      change Real.cos (ecPhase G sign j j u (B.good u)) ≤ 1 / 2
      rw [show ecPhase G sign j j u (B.good u) = _ from ec_good_phase_eq_arccos G past, Real.cos_arccos]
      · exact goodCos
      · linarith [div_pos (G.epsilon_positive j) (G.rates_positive sign j u past)]
      · linarith
    have ownCos := Real.strictAntiOn_cos.antitoneOn
      (show th L sign j u (B.good u) ∈ Icc 0 Real.pi from ⟨θGood.1.le, by linarith [θGood.2, Real.pi_pos]⟩)
      (show th L sign j u t ∈ Icc 0 Real.pi from ⟨θGood.1.le.trans θle, by linarith [Real.pi_pos]⟩) θle
    have θnonneg : 0 ≤ th L sign j u t := θGood.1.le.trans θle
    have nonnegCos : 0 ≤ Real.cos (th L sign j u t) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], θt.le⟩
    have nonnegSin : 0 ≤ Real.sin (th L sign j u t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi θnonneg (by linarith [Real.pi_pos])
    have sine : 1 / 2 ≤ Real.sin (th L sign j u t) := by
      by_contra! less
      have cosSq := mul_self_le_mul_self nonnegCos (ownCos.trans halfCos)
      have sinSq := mul_self_le_mul_self nonnegSin less.le
      nlinarith [Real.sin_sq_add_cos_sq (th L sign j u t)]
    obtain ⟨d, deriv, _, upper⟩ := raisedSide_barrier_derivative_bounds G past G.sideWeight_positive.le
      (ratio := 0) le_rfl (by simp) error large checked sine
      (fun l greater => (by have bound := l.isLt; omega : False).elim)
    have realBound := G.angular_real sign j j (atHeight sign u t) le_rfl checked
    rw [atHeight_re] at realBound
    have reference : P.referenceLog j u - 1 ≤ rl L sign j u t := by
      change P.referenceLog j u - 1 ≤ (L.logarithm j (atHeight sign u t)).re
      linarith only [(abs_le.mp realBound).1, error]
    have slope := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr reference) (G.rates_positive sign j u past).le
    exact ⟨d, deriv, upper.trans (by dsimp [D]; linarith only [slope])⟩
  have drop : D * (y - b) ≤ -f y - (-f b) := by
    apply (convex_Icc b y).mul_sub_le_image_sub_of_le_deriv _ _ _ b (left_mem_Icc.mpr above)
      y (right_mem_Icc.mpr above) above
    · intro t ht
      exact ((derivative t ht).choose_spec.1.neg).continuousAt.continuousWithinAt
    · intro t ht
      exact ((derivative t (interior_subset ht)).choose_spec.1.neg).differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨d, df, negative⟩ := derivative t (interior_subset ht)
      change D ≤ deriv (-f) t
      rw [df.neg.deriv]
      linarith
  change f y ≤ f b - D * (y - b)
  linarith

#print axioms finalBarrierDrop_above_side

end Hilbert16.CleanRoom.JointGrowth
