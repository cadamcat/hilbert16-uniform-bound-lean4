import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.GraphBandIntersection
/-! # A common angular geometry with the selected contours -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  (D E : AngularGeometry P)
  (contours : ∀ sign j u, (D.room sign j).start < u → (E.room sign j).start < u →
    (D.room sign j).good u = (E.room sign j).good u ∧ (D.room sign j).side u = (E.room sign j).side u)
  (epsilon : ∀ j, D.epsilon j = E.epsilon j)

private theorem increaseMultiplier {c d a x : ℝ} (pos : 0 < c) (larger : c ≤ d)
    (nonnegative : 0 ≤ a) (bound : a ≤ c * x) : a ≤ d * x :=
  bound.trans (mul_le_mul_of_nonneg_right larger
    ((mul_nonneg_iff_of_pos_left pos).mp (nonnegative.trans bound)))

private theorem enteringExceptional_nonnegative (j : Fin m) : 0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split
  · unfold FreePath.exceptional
    split
    · exact zero_le_one
    · rename_i node x anchor
      exact Real.log_nonneg (by linarith [P.uncapped_positive _ _ anchor])
  · exact le_rfl

/-- Intersect angular rooms on the same path with their shared good contours,
side contours and join parameters. The first determination remains the one
read on the smaller rooms. The numerical constant and buffer power bound
both originals. Source: `02-flags.tex:581–774`; `03-separation.tex:91–147,191–204`. -/
def intersectAngularRooms : AngularGeometry P := by
  let room := fun sign j => intersectBandRooms (D.room sign j) (E.room sign j) (contours sign j)
  let constant := max D.constant E.constant
  let power := max D.bufferPower E.bufferPower
  have left : D.constant ≤ constant := le_max_left _ _
  have right : E.constant ≤ constant := le_max_right _ _
  have positive : 0 < constant := D.constant_positive.trans_le left
  have dom (sign : Bool) (j : Fin m) :
      (room sign j).domain = (D.room sign j).domain ∩ (E.room sign j).domain :=
    intersectBandRooms_domain _ _ _
  have collar (sign : Bool) (j : Fin m) :
      (room sign j).collar = (D.room sign j).collar ∩ (E.room sign j).collar :=
    intersectBandRooms_collar _ _ _
  have fringe (sign : Bool) (j : Fin m) :
      (room sign j).fringe = (D.room sign j).fringe ∩ (E.room sign j).fringe :=
    intersectBandRooms_fringe _ _ _
  have sub sign j : (room sign j).domain ⊆ (D.room sign j).domain := by
    rw [dom]
    exact inter_subset_left
  have smallCollar sign j : (room sign j).collar ⊆ (D.room sign j).collar := by
    rw [collar]
    exact inter_subset_left
  have smallFringe sign j : (room sign j).fringe ⊆ (D.room sign j).fringe := by
    rw [fringe]
    exact inter_subset_left
  have first sign j u (h : (room sign j).start < u) : (D.room sign j).start < u :=
    (le_max_left _ _).trans_lt h
  have second sign j u (h : (room sign j).start < u) : (E.room sign j).start < u :=
    (le_max_right _ _).trans_lt h
  have beforeD {u : ℝ} (h : max D.commonStart E.commonStart < u) : D.commonStart < u :=
    (le_max_left _ _).trans_lt h
  have beforeE {u : ℝ} (h : max D.commonStart E.commonStart < u) : E.commonStart < u :=
    (le_max_right _ _).trans_lt h
  have sideWidth (G : AngularGeometry P) (c : G.constant ≤ constant) (p : G.bufferPower ≤ power)
      sign j u (past : (G.room sign j).start < u) :
      1 / (constant * P.rate j u * (1 + P.referenceLog j u) ^ power) ≤ (G.room sign j).sideWidth u := by
    have base := G.reference_positive sign j j u past
    have plus : 1 ≤ 1 + P.referenceLog j u := by linarith
    have rate := G.rates_positive sign j u past
    refine (div_le_div_of_nonneg_left zero_le_one (by positivity [G.constant_positive]) ?_).trans
      (G.side_width_lower sign j u past)
    exact mul_le_mul (mul_le_mul_of_nonneg_right c rate.le) (pow_le_pow_right₀ plus p)
      (by positivity) (by positivity)
  have inwardDenominator (sign : Bool) (j : Fin m) {z : ℂ} (hit : z ∈ (D.room sign j).domain) :
      P.scale j z.re / (constant * Real.rpow (P.referenceLog j z.re) (D.sidePower + 1)) ≤
      P.scale j z.re / (D.constant * Real.rpow (P.referenceLog j z.re) (D.sidePower + 1)) := by
    have base : 0 < P.referenceLog j z.re :=
      zero_lt_one.trans (D.reference_positive sign j j z.re hit.1)
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le
      (mul_pos D.constant_positive (Real.rpow_pos_of_pos base _))
      (mul_le_mul_of_nonneg_right left (Real.rpow_pos_of_pos base _).le)
  refine { D with
    room := room
    commonStart := max D.commonStart E.commonStart
    common_start := fun sign j => by
      change max (D.room sign j).start (E.room sign j).start = _
      rw [D.common_start, E.common_start]
    path_start := D.path_start.trans (le_max_left _ _)
    domain_inside := fun sign j => (sub sign j).trans (D.domain_inside sign j)
    path_domain := fun sign j => (sub sign j).trans (D.path_domain sign j)
    constant := constant
    constant_positive := positive
    bufferPower := power
    reference_positive := fun sign j i u past => D.reference_positive sign j i u (first sign j u past)
    real_rate_bounds := ?_
    real_rate_order := fun sign j i l u past order => D.real_rate_order sign j i l u (first sign j u past) order
    real_gap_bounds := ?_
    relative_gap_speed := fun sign j i h u past =>
      (D.relative_gap_speed sign j i h u (first sign j u past)).trans
        (mul_le_mul_of_nonneg_right left (D.rates_positive sign ⟨i.val + 1, h⟩ u (by
          rw [D.common_start, ← D.common_start sign j]
          exact first sign j u past)).le)
    reference_jet_bounds := ?_
    gap_jet_bounds := ?_
    second_rate_small := fun sign j i u past => D.second_rate_small sign j i u (first sign j u past)
    angular_width := fun sign j z hit => (D.angular_width sign j z (sub sign j hit)).trans
      (div_le_div_of_nonneg_right left (D.rates_positive sign j z.re (first sign j z.re hit.1)).le)
    angular_real := fun sign j i z order hit => D.angular_real sign j i z order (sub sign j hit)
    angular_imaginary := fun sign j i z order hit => D.angular_imaginary sign j i z order (sub sign j hit)
    angular_gap := fun sign j i l z ji il hit => D.angular_gap sign j i l z ji il (sub sign j hit)
    angular_speed := fun sign j i z order hit => D.angular_speed sign j i z order (sub sign j hit)
    vertical_real_speed := fun sign j i z order hit => D.vertical_real_speed sign j i z order (sub sign j hit)
    horizontal_phase := fun sign j => by
      obtain ⟨c, U, bound⟩ := D.horizontal_phase sign j
      exact ⟨c, U, fun z hit late => bound z (sub sign j hit) late⟩
    free_path_jets := ?_
    collar_width_lower := ?_
    collar_width_upper := ?_
    collar_width_quarter := fun sign j u past =>
      (min_le_left _ _).trans (D.collar_width_quarter sign j u (first sign j u past))
    side_width_lower := fun sign j u past =>
      le_min (sideWidth D left (le_max_left _ _) sign j u (first sign j u past))
        (sideWidth E right (le_max_right _ _) sign j u (second sign j u past))
    rates_positive := fun sign j u past => D.rates_positive sign j u (first sign j u past)
    good_equation := fun sign j u past => D.good_equation sign j u (first sign j u past)
    good_phase := fun sign j u past => D.good_phase sign j u (first sign j u past)
    side_equation := fun sign j u past => D.side_equation sign j u (first sign j u past)
    side_approximation := fun sign j z hit => D.side_approximation sign j z (sub sign j hit)
    good_cost := ?_
    retained_buffer := ?_
    side_buffer := fun sign j z hit => (add_le_add le_rfl
      (inwardDenominator sign j (smallFringe sign j hit).1)).trans
      (D.side_buffer sign j z (smallFringe sign j hit))
    later_ratio := fun sign j i l z ji il hit => D.later_ratio sign j i l z ji il (smallFringe sign j hit)
    later_join_cost := fun sign j i z ji hit => D.later_join_cost sign j i z ji (smallCollar sign j hit)
    exceptional_speed_bound := fun sign j hj z hit => (D.exceptional_speed_bound sign j hj z (sub sign j hit)).trans
      (add_le_add (mul_le_mul_of_nonneg_right left (enteringExceptional_nonnegative j)) le_rfl)
    exceptional_large_speed := fun sign j hj u past large =>
      (div_le_div_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) D.constant_positive left).trans
        (D.exceptional_large_speed sign j hj u (first sign j u past) (left.trans_lt large))
    entering_boundary := ?_
    contours_nested := ?_
    inward_positive := fun sign j z hit below => D.inward_positive sign j z (sub sign j hit) below
    inward_buffer := fun sign j z hit below => (add_le_add le_rfl (inwardDenominator sign j (sub sign j hit))).trans
      (D.inward_buffer sign j z (sub sign j hit) below)
    entering_overlap := ?_
    fringe_overlap := ?_
    root_ray := ?_
    first_lower := fun j zero sign u past =>
      (neg_le_neg (le_max_left _ _)).trans (D.first_lower j zero sign u (beforeD past)) }
  · intro sign j i u past
    have cut := first sign j u past
    obtain ⟨lower, upper⟩ := D.real_rate_bounds sign j i u cut
    have ref := D.reference_positive sign j i u cut
    have rate := D.rates_positive sign i u (by rw [D.common_start, ← D.common_start sign j]; exact cut)
    refine ⟨(div_le_div_of_nonneg_left (zero_lt_one.trans ref).le D.constant_positive left).trans lower, ?_⟩
    rw [mul_assoc] at upper ⊢
    exact increaseMultiplier D.constant_positive left rate.le upper
  · intro sign j i l u past order
    have cut := first sign j u past
    obtain ⟨lower, upper⟩ := D.real_gap_bounds sign j i l u cut order
    have rate := sub_pos.mpr (D.real_rate_order sign j i l u cut order)
    refine ⟨?_, ?_⟩
    · by_cases gap : 0 ≤ P.referenceLog i u - P.referenceLog l u
      · exact (div_le_div_of_nonneg_left gap D.constant_positive left).trans lower
      · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge gap) positive.le).trans rate.le
    · rw [mul_assoc] at upper ⊢
      exact increaseMultiplier D.constant_positive left rate.le upper
  · intro sign j i r u yes finite past
    have bound := D.reference_jet_bounds sign j i r u yes finite (first sign j u past)
    rw [mul_assoc] at bound ⊢
    exact increaseMultiplier D.constant_positive left (norm_nonneg _) bound
  · intro sign j i l r u order yes finite past
    have bound := D.gap_jet_bounds sign j i l r u order yes finite (first sign j u past)
    rw [mul_assoc] at bound ⊢
    exact increaseMultiplier D.constant_positive left (norm_nonneg _) bound
  · intro sign j l r z order finite hit
    exact (D.free_path_jets sign j l r z order finite (sub sign j hit)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right left
        (zero_lt_one.trans (D.reference_positive sign j (F.freeNode l) z.re (first sign j z.re hit.1))).le))
  · intro sign j u past
    have rate := D.rates_positive sign j u (first sign j u past)
    have lowerG (G : AngularGeometry P) (larger : G.constant ≤ constant) (join : G.epsilon j = D.epsilon j)
        (after : (G.room sign j).start < u) :
        D.epsilon j / (constant * (P.rate j u) ^ 2) ≤ (G.room sign j).collarWidth u := by
      have lower := G.collar_width_lower sign j u after
      rw [join] at lower
      exact (div_le_div_of_nonneg_left (D.epsilon_positive j).le (by positivity [G.constant_positive])
        (mul_le_mul_of_nonneg_right larger (sq_nonneg _))).trans lower
    exact le_min (lowerG D left rfl (first sign j u past))
      (lowerG E right (epsilon j).symm (second sign j u past))
  · intro sign j u past
    have rate := D.rates_positive sign j u (first sign j u past)
    exact (min_le_left _ _).trans ((D.collar_width_upper sign j u (first sign j u past)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right left (D.epsilon_positive j).le) (sq_nonneg _)))
  · intro sign j z hit
    have positiveCost : 0 ≤ P.joinCost j z.re :=
      div_nonneg (Real.exp_pos _).le (D.rates_positive sign j z.re (first sign j z.re hit.1.1)).le
    exact (D.good_cost sign j z (smallCollar sign j hit)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right left (D.epsilon_positive j).le) positiveCost)
  · intro sign j i z order hit
    have base := D.reference_positive sign j i z.re (first sign j z.re hit.1)
    exact (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
      (pow_le_pow_right₀ (by linarith : 1 ≤ 1 + P.referenceLog i z.re) (le_max_left _ _))).trans
      (D.retained_buffer sign j i z order (sub sign j hit))
  · intro sign j h u past
    let prev : Fin m := ⟨j.val - 1, by omega⟩
    change max ((D.room sign j).lower u) ((E.room sign j).lower u) =
      (D.room sign prev).good u - min ((D.room sign prev).collarWidth u) ((E.room sign prev).collarWidth u)
    have good := (contours sign prev u (by rw [D.common_start]; exact beforeD past)
      (by rw [E.common_start]; exact beforeE past)).1
    rw [D.entering_boundary sign j h u (beforeD past), E.entering_boundary sign j h u (beforeE past), ← good]
    by_cases width : (D.room sign prev).collarWidth u ≤ (E.room sign prev).collarWidth u
    · rw [min_eq_left width, max_eq_left (sub_le_sub_left width _)]
    · have other := le_of_not_ge width
      rw [min_eq_right other, max_eq_right (sub_le_sub_left other _)]
  · intro sign j h u past
    exact (add_le_add le_rfl (min_le_left _ _)).trans_lt
      ((D.contours_nested sign j h u (beforeD past)).trans_le (sub_le_sub_left (min_le_left _ _) _))
  · intro sign j h z hit
    rw [collar] at hit
    rw [dom]
    exact ⟨D.entering_overlap sign j h hit.1, E.entering_overlap sign j h hit.2⟩
  · intro sign j h z hit
    rw [fringe] at hit
    rw [dom]
    exact ⟨D.fringe_overlap sign j h hit.1, E.fringe_overlap sign j h hit.2⟩
  · intro j zero sign u past
    rw [dom]
    exact ⟨D.root_ray j zero sign u (first sign j u past), E.root_ray j zero sign u (second sign j u past)⟩

#print axioms intersectAngularRooms

end Hilbert16.CleanRoom
