import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.GraphAngularIntersection
import Hilbert16.OneRateLayers.PathSupply.Pending.GeometryChartCut
/-! # Earlier angular rooms for native samples -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

private def blend (w a b : ℝ) : ℝ := (1 - w) * a + w * b

@[simp] private theorem blend_zero (a b : ℝ) : blend 0 a b = a := by simp [blend]

@[simp] private theorem blend_one (a b : ℝ) : blend 1 a b = b := by simp [blend]

@[simp] private theorem blend_same (w a : ℝ) : blend w a a = a := by unfold blend; ring

private theorem blend_le {w a b c d : ℝ} (nonnegative : 0 ≤ w) (leOne : w ≤ 1) (left : a ≤ c) (right : b ≤ d) :
    blend w a b ≤ blend w c d :=
  add_le_add (mul_le_mul_of_nonneg_left left (sub_nonneg.mpr leOne)) (mul_le_mul_of_nonneg_left right nonnegative)

private theorem blend_lt {w a b c d : ℝ} (nonnegative : 0 ≤ w) (leOne : w ≤ 1) (left : a < c) (right : b < d) :
    blend w a b < blend w c d := by
  rcases nonnegative.eq_or_lt with rfl | positive
  · simpa only [blend_zero] using left
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left left.le (sub_nonneg.mpr leOne))
      (mul_lt_mul_of_pos_left right positive)

private theorem continuous_blend {w a b : ℝ → ℝ} (hw : Continuous w) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun u => blend (w u) (a u) (b u)) :=
  ((continuous_const.sub hw).mul ha).add (hw.mul hb)

section Band

variable {sign : Bool} (D E : BandRoom sign) (w : ℝ → ℝ)
  (controls : ∀ u, 0 ≤ w u ∧ w u ≤ 1) (continuous : Continuous w)
  (late : ∀ u, w u ≠ 0 → E.start < u)
  (contours : ∀ u, D.start < u → E.start < u → D.good u = E.good u ∧ D.side u = E.side u)

/-- Keep the earlier bands until a later narrowing is available. The
selected good and side contours do not move in the transition.
Source: `02-flags.tex:581–630`; `03-separation.tex:91–112,142–147`. -/
def blendBandRoom : BandRoom sign where
  start := D.start
  lower u := blend (w u) (D.lower u) (E.lower u)
  good := D.good
  side := D.side
  upper u := blend (w u) (D.upper u) (E.upper u)
  collarWidth u := blend (w u) (D.collarWidth u) (E.collarWidth u)
  sideWidth u := blend (w u) (D.sideWidth u) (E.sideWidth u)
  continuous_lower := continuous_blend continuous D.continuous_lower E.continuous_lower
  continuous_good := D.continuous_good
  continuous_side := D.continuous_side
  continuous_upper := continuous_blend continuous D.continuous_upper E.continuous_upper
  smooth_good := D.smooth_good
  collar_positive u past := by
    by_cases zero : w u = 0
    · simpa only [zero, blend_zero] using D.collar_positive u past
    · have h := blend_lt (controls u).1 (controls u).2 (D.collar_positive u past) (E.collar_positive u (late u zero))
      simpa only [blend_same] using h
  side_positive u past := by
    by_cases zero : w u = 0
    · simpa only [zero, blend_zero] using D.side_positive u past
    · have h := blend_lt (controls u).1 (controls u).2 (D.side_positive u past) (E.side_positive u (late u zero))
      simpa only [blend_same] using h
  collar_small u past := by
    refine ⟨(D.collar_small u past).1, ?_⟩
    by_cases zero : w u = 0
    · simpa only [zero, blend_zero] using (D.collar_small u past).2
    · have h := (E.collar_small u (late u zero)).2
      rw [← (contours u past (late u zero)).1] at h
      simpa only [blend_same] using blend_lt (controls u).1 (controls u).2 (D.collar_small u past).2 h
  ordered u past := by
    by_cases zero : w u = 0
    · simpa only [zero, blend_zero] using D.ordered u past
    · obtain ⟨dLower, dMiddle, dUpper⟩ := D.ordered u past
      obtain ⟨eLower, eMiddle, eUpper⟩ := E.ordered u (late u zero)
      obtain ⟨good, side⟩ := contours u past (late u zero)
      rw [← good] at eLower
      rw [← good, ← side] at eMiddle
      rw [← side] at eUpper
      have lower := blend_lt (controls u).1 (controls u).2 dLower eLower
      have middle := blend_lt (controls u).1 (controls u).2 dMiddle eMiddle
      have upper := blend_lt (controls u).1 (controls u).2 dUpper eUpper
      dsimp [blend] at lower middle upper ⊢
      exact ⟨by linarith, by linarith, by linarith⟩

end Band

#print axioms blendBandRoom

private theorem increaseMultiplier {c d a x : ℝ} (pos : 0 < c) (larger : c ≤ d)
    (nonnegative : 0 ≤ a) (bound : a ≤ c * x) : a ≤ d * x :=
  bound.trans (mul_le_mul_of_nonneg_right larger
    ((mul_nonneg_iff_of_pos_left pos).mp (nonnegative.trans bound)))

private theorem enteringExceptional_nonnegative {m k : ℕ} {F : FlagSignature m k} {P : FreePath F} (j : Fin m) : 0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split
  · unfold FreePath.exceptional
    split
    · exact zero_le_one
    · rename_i node x anchor
      exact Real.log_nonneg (by linarith [P.uncapped_positive _ _ anchor])
  · exact le_rfl


section Angular

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  (D E : AngularGeometry P)
  (contours : ∀ sign j u, (D.room sign j).start < u → (E.room sign j).start < u →
    (D.room sign j).good u = (E.room sign j).good u ∧ (D.room sign j).side u = (E.room sign j).side u)
  (epsilon : ∀ j, D.epsilon j = E.epsilon j)
  (w : ℝ → ℝ) (controls : ∀ u, 0 ≤ w u ∧ w u ≤ 1) (continuous : Continuous w)
  (late : ∀ u, w u ≠ 0 → max D.commonStart E.commonStart < u)

/-- Use the earlier geometry before the later common rooms are available.
At full weight the bands are inside both geometries. The original path,
angular determinations and good contours are retained throughout.
Source: `02-flags.tex:581–774`; `03-separation.tex:91–147,191–204`; `04-calculus.tex:46–77`. -/
def blendAngularRooms : AngularGeometry P := by
  let I := intersectAngularRooms D E contours epsilon
  let room := fun sign j => blendBandRoom (D.room sign j) (I.room sign j) w controls continuous
    (fun u nonzero => (I.common_start sign j).trans_lt (late u nonzero)) (fun _ _ _ => ⟨rfl, rfl⟩)
  let constant := max D.constant E.constant
  let power := max D.bufferPower E.bufferPower
  have left : D.constant ≤ constant := le_max_left _ _
  have positive : 0 < constant := D.constant_positive.trans_le left
  have collarBound sign j u : (room sign j).collarWidth u ≤ (D.room sign j).collarWidth u := by
    change blend (w u) _ (min _ _) ≤ _
    simpa only [blend_same] using blend_le (controls u).1 (controls u).2 (le_refl ((D.room sign j).collarWidth u)) (min_le_left (D.room sign j |>.collarWidth u) (E.room sign j |>.collarWidth u))
  have sideBound sign j u : (room sign j).sideWidth u ≤ (D.room sign j).sideWidth u := by
    change blend (w u) _ (min _ _) ≤ _
    simpa only [blend_same] using blend_le (controls u).1 (controls u).2 (le_refl ((D.room sign j).sideWidth u)) (min_le_left (D.room sign j |>.sideWidth u) (E.room sign j |>.sideWidth u))
  have lowerBound sign j u : (D.room sign j).lower u ≤ (room sign j).lower u := by
    change _ ≤ blend (w u) _ (max _ _)
    simpa only [blend_same] using blend_le (controls u).1 (controls u).2 (le_refl ((D.room sign j).lower u)) (le_max_left (D.room sign j |>.lower u) (E.room sign j |>.lower u))
  have upperBound sign j u : (room sign j).upper u ≤ (D.room sign j).upper u := by
    change blend (w u) _ (min _ _) ≤ _
    simpa only [blend_same] using blend_le (controls u).1 (controls u).2 (le_refl ((D.room sign j).upper u)) (min_le_left (D.room sign j |>.upper u) (E.room sign j |>.upper u))
  have sub sign j : (room sign j).domain ⊆ (D.room sign j).domain := by
    intro z hit
    exact ⟨hit.1, (lowerBound sign j z.re).trans_lt hit.2.1, hit.2.2.trans_le (upperBound sign j z.re)⟩
  have smallCollar sign j : (room sign j).collar ⊆ (D.room sign j).collar :=
    fun z hit => ⟨sub sign j hit.1, hit.2.trans_le (collarBound sign j z.re)⟩
  have smallFringe sign j : (room sign j).fringe ⊆ (D.room sign j).fringe :=
    fun z hit => ⟨sub sign j hit.1, (sub_le_sub_left (collarBound sign j z.re) _).trans_lt hit.2.1, hit.2.2⟩
  have first sign j u (h : (room sign j).start < u) : (D.room sign j).start < u := h
  have beforeD {u : ℝ} (h : D.commonStart < u) : D.commonStart < u := h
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
  have entering (sign : Bool) (j : Fin m) (h : 0 < j.val) (u : ℝ) (past : D.commonStart < u) :
      (room sign j).lower u = (room sign ⟨j.val - 1, by omega⟩).good u - (room sign ⟨j.val - 1, by omega⟩).collarWidth u := by
    let prev : Fin m := ⟨j.val - 1, by omega⟩
    change blend (w u) ((D.room sign j).lower u) ((I.room sign j).lower u) =
      (D.room sign prev).good u - blend (w u) ((D.room sign prev).collarWidth u) ((I.room sign prev).collarWidth u)
    rw [D.entering_boundary sign j h u past]
    by_cases zero : w u = 0
    · simp only [zero, blend_zero, prev]
    · have hI := I.entering_boundary sign j h u (late u zero)
      change _ = (D.room sign prev).good u - _ at hI
      rw [hI]
      unfold blend
      ring
  have nested (sign : Bool) (j : Fin m) (h : j.val + 1 < m) (u : ℝ) (past : D.commonStart < u) :
      (room sign j).side u + (room sign j).sideWidth u <
      (room sign ⟨j.val + 1, h⟩).good u - (room sign ⟨j.val + 1, h⟩).collarWidth u :=
    (add_le_add le_rfl (sideBound sign j u)).trans_lt
      ((D.contours_nested sign j h u past).trans_le (sub_le_sub_left (collarBound sign ⟨j.val + 1, h⟩ u) _))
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
      (collarBound sign j u).trans (D.collar_width_quarter sign j u (first sign j u past))
    side_width_lower := ?_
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
    entering_boundary := entering
    contours_nested := nested
    inward_positive := fun sign j z hit below => D.inward_positive sign j z (sub sign j hit) below
    inward_buffer := fun sign j z hit below => (add_le_add le_rfl (inwardDenominator sign j (sub sign j hit))).trans
      (D.inward_buffer sign j z (sub sign j hit) below)
    entering_overlap := ?_
    fringe_overlap := ?_
    root_ray := ?_
    first_lower := fun j zero sign u past =>
      (neg_le_neg (lowerBound sign j u)).trans (D.first_lower j zero sign u past) }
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
    have early := lowerG D left rfl (first sign j u past)
    change D.epsilon j / (constant * (P.rate j u) ^ 2) ≤ blend (w u) _ _
    by_cases zero : w u = 0
    · simpa only [zero, blend_zero] using early
    · have later : D.epsilon j / (constant * (P.rate j u) ^ 2) ≤ (I.room sign j).collarWidth u :=
        I.collar_width_lower sign j u ((I.common_start sign j).trans_lt (late u zero))
      simpa only [blend_same] using blend_le (controls u).1 (controls u).2 early later
  · intro sign j u past
    have rate := D.rates_positive sign j u (first sign j u past)
    exact (collarBound sign j u).trans ((D.collar_width_upper sign j u (first sign j u past)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right left (D.epsilon_positive j).le) (sq_nonneg _)))
  · intro sign j u past
    change 1 / (constant * P.rate j u * (1 + P.referenceLog j u) ^ power) ≤ blend (w u) _ _
    have early := sideWidth D left (le_max_left _ _) sign j u past
    by_cases zero : w u = 0
    · simpa only [zero, blend_zero] using early
    · have later : 1 / (constant * P.rate j u * (1 + P.referenceLog j u) ^ power) ≤ (I.room sign j).sideWidth u :=
        I.side_width_lower sign j u ((I.common_start sign j).trans_lt (late u zero))
      simpa only [blend_same] using blend_le (controls u).1 (controls u).2 early later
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
  · intro sign j h z hit
    let prev : Fin m := ⟨j.val - 1, by omega⟩
    have past : D.commonStart < z.re := (D.common_start sign prev).symm.trans_lt hit.1.1
    have startJ : (room sign j).start < z.re := (D.common_start sign j).trans_lt past
    have width := (room sign prev).collar_positive z.re hit.1.1
    have edge := ((room sign prev).ordered z.re hit.1.1).2.1
    have afterSide := (room sign prev).side_positive z.re hit.1.1
    have ordered := (room sign j).ordered z.re startJ
    have currentCollar := (room sign j).collar_positive z.re startJ
    have currentSide := (room sign j).side_positive z.re startJ
    have next : prev.val + 1 < m := by dsimp [prev]; omega
    have index : (⟨prev.val + 1, next⟩ : Fin m) = j := by apply Fin.ext; dsimp [prev]; omega
    have cross := nested sign prev next z.re past
    rw [index] at cross
    have lo := entering sign j h z.re past
    have close := abs_lt.mp hit.2
    exact ⟨startJ, by linarith [close.1], by linarith [close.2, ordered.2.1, ordered.2.2]⟩
  · intro sign j h z hit
    let next : Fin m := ⟨j.val + 1, h⟩
    have past : D.commonStart < z.re := (D.common_start sign j).symm.trans_lt hit.1.1
    have startNext : (room sign next).start < z.re := (D.common_start sign next).trans_lt past
    have advance : 0 < next.val := by dsimp [next]; omega
    have prev : (⟨next.val - 1, by omega⟩ : Fin m) = j := by apply Fin.ext; simp [next]
    have lo := entering sign next advance z.re past
    rw [prev] at lo
    have cross := nested sign j h z.re past
    have leftWidth := (room sign j).side_positive z.re hit.1.1
    have rightWidth := (room sign next).side_positive z.re startNext
    have ordered := (room sign next).ordered z.re startNext
    have collar := (room sign next).collar_positive z.re startNext
    have upper : (room sign j).side z.re < (room sign next).upper z.re := by
      change _ < (room sign next).good z.re - (room sign next).collarWidth z.re at cross
      linarith [ordered.2.1, ordered.2.2]
    exact ⟨startNext, lo.trans_lt hit.2.1, hit.2.2.trans_lt upper⟩
  · intro j zero sign u past
    have root := D.root_ray j zero sign u past
    change (D.room sign j).start < u ∧
      blend (w u) ((D.room sign j).lower u) ((I.room sign j).lower u) < signedHeight sign (u : ℂ) ∧
      signedHeight sign (u : ℂ) < blend (w u) ((D.room sign j).upper u) ((I.room sign j).upper u)
    by_cases firstWeight : w u = 0
    · exact ⟨past, by simpa only [Complex.ofReal_re, firstWeight, blend_zero] using root.2.1,
        by simpa only [Complex.ofReal_re, firstWeight, blend_zero] using root.2.2⟩
    · have native := I.root_ray j zero sign u ((I.common_start sign j).trans_lt (late u firstWeight))
      have lo := blend_lt (controls u).1 (controls u).2 root.2.1 native.2.1
      have hi := blend_lt (controls u).1 (controls u).2 root.2.2 native.2.2
      exact ⟨past, by simpa only [blend_same, Complex.ofReal_re] using lo,
        by simpa only [blend_same, Complex.ofReal_re] using hi⟩

/-- The entire narrowing stays in the admitted reference. At full weight
it lies in the actual native band at every sample.
Source: `03-separation.tex:91–112,142–147`; `04-calculus.tex:46–77,695–713`. -/
theorem blendAngularRooms_inside (sign : Bool) (j : Fin m) (z : ℂ)
    (hit : z ∈ ((blendAngularRooms D E contours epsilon w controls continuous late).room sign j).domain) :
    z ∈ (D.room sign j).domain ∧ (w z.re = 1 → z ∈ (E.room sign j).domain) := by
  have low := hit.2.1
  have high := hit.2.2
  change blend (w z.re) ((D.room sign j).lower z.re)
    (max ((D.room sign j).lower z.re) ((E.room sign j).lower z.re)) < signedHeight sign z at low
  change signedHeight sign z < blend (w z.re) ((D.room sign j).upper z.re)
    (min ((D.room sign j).upper z.re) ((E.room sign j).upper z.re)) at high
  refine ⟨⟨hit.1, ?_, ?_⟩, ?_⟩
  · have lower : (D.room sign j).lower z.re ≤ blend (w z.re) ((D.room sign j).lower z.re)
        (max ((D.room sign j).lower z.re) ((E.room sign j).lower z.re)) := by
      simpa only [blend_same] using blend_le (controls z.re).1 (controls z.re).2
        (le_refl ((D.room sign j).lower z.re)) (le_max_left ((D.room sign j).lower z.re) ((E.room sign j).lower z.re))
    exact lower.trans_lt low
  · have upper : blend (w z.re) ((D.room sign j).upper z.re)
        (min ((D.room sign j).upper z.re) ((E.room sign j).upper z.re)) ≤ (D.room sign j).upper z.re := by
      simpa only [blend_same] using blend_le (controls z.re).1 (controls z.re).2
        (le_refl ((D.room sign j).upper z.re)) (min_le_left ((D.room sign j).upper z.re) ((E.room sign j).upper z.re))
    exact high.trans_le upper
  · intro full
    have after := (le_max_right D.commonStart E.commonStart).trans_lt (late z.re (by rw [full]; exact one_ne_zero))
    rw [full, blend_one] at low high
    exact ⟨(E.common_start sign j).trans_lt after, (le_max_right _ _).trans_lt low, high.trans_le (min_le_right _ _)⟩

/-- The continuous narrowing begins strictly after the native cut and is
complete by the prescribed positive sampling distance. -/
def roomNarrowingWeight (start distance : ℝ) (u : ℝ) : ℝ :=
  min 1 (max 0 ((u - start) / distance))

theorem roomNarrowingWeight_spec (start distance : ℝ) (positive : 0 < distance) :
    (∀ u, 0 ≤ roomNarrowingWeight start distance u ∧ roomNarrowingWeight start distance u ≤ 1) ∧
    Continuous (roomNarrowingWeight start distance) ∧
    (∀ u, roomNarrowingWeight start distance u ≠ 0 → start < u) ∧
    ∀ u, start + distance ≤ u → roomNarrowingWeight start distance u = 1 := by
  refine ⟨fun _ => ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩,
    continuous_const.min (continuous_const.max ((continuous_id.sub continuous_const).div_const _)), ?_, ?_⟩
  · intro u nonzero
    by_contra! before
    apply nonzero
    unfold roomNarrowingWeight
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr before) positive.le), min_eq_right zero_le_one]
  · intro u past
    unfold roomNarrowingWeight
    apply min_eq_left
    exact (le_div_iff₀ positive).mpr (by linarith) |>.trans (le_max_right _ _)

end Angular

#print axioms blendAngularRooms
#print axioms blendAngularRooms_inside
#print axioms roomNarrowingWeight_spec

end Hilbert16.CleanRoom

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The buffered reference keeps its earlier cut and original determinations.
It is already inside the native bands by the first sampling ordinate.
Source: `03-separation.tex:91–112,142–147`; `04-calculus.tex:46–77,695–713`. -/
theorem exists_chartGeometry_at_sample_range (D E : AngularGeometry P)
    (contours : ∀ sign j u, (D.room sign j).start < u → (E.room sign j).start < u →
      (D.room sign j).good u = (E.room sign j).good u ∧ (D.room sign j).side u = (E.room sign j).side u)
    (epsilon : ∀ j, D.epsilon j = E.epsilon j) (starts : D.commonStart ≤ E.commonStart)
    (cut distance : ℝ) (later : D.commonStart ≤ cut) (positive : 0 < distance) :
    ∃ G : AngularGeometry P,
      G.commonStart = cut ∧ G.determination = D.determination ∧ G.sideWeight = D.sideWeight ∧
      G.sidePower = D.sidePower ∧ G.epsilon = D.epsilon ∧ G.constant = max D.constant E.constant ∧ G.error = D.error ∧
      G.jetOrder = D.jetOrder ∧ G.polylogPower = D.polylogPower ∧ G.bufferPower = max (max D.bufferPower E.bufferPower) 6 ∧
      (∀ sign j, (G.room sign j).good = (D.room sign j).good ∧ (G.room sign j).side = (D.room sign j).side ∧
        (G.room sign j).domain ⊆ (D.room sign j).domain) ∧
      (∀ sign j z, E.commonStart + distance ≤ z.re → z ∈ (G.room sign j).domain → z ∈ (E.room sign j).domain) ∧
      (∀ sign j u, G.commonStart < u →
        (G.room sign j).upper u ≤ (G.room sign j).side u + 2 * (G.room sign j).sideWidth u ∧
        (G.room sign j).sideWidth u ≤ 2 / (G.constant * P.rate j u * (1 + P.referenceLog j u) ^ G.bufferPower)) ∧
      (∀ sign (j : Fin m), j.val = 0 → ∀ u, G.commonStart < u → -(1 / P.rate j u) ≤ (G.room sign j).lower u) ∧
      G.sideDefining = D.sideDefining := by
  obtain ⟨controls, continuous, late, full⟩ := roomNarrowingWeight_spec E.commonStart distance positive
  let w := roomNarrowingWeight E.commonStart distance
  have lateBand (u : ℝ) (nonzero : w u ≠ 0) : max D.commonStart E.commonStart < u := by
    rw [max_eq_right starts]
    exact late u nonzero
  let I := blendAngularRooms D E contours epsilon w controls continuous lateBand
  have after : I.commonStart ≤ cut := later
  let rect := I.restrictStart cut after
  obtain ⟨G, start, det, weight, power, angle, mass, error, jet, logPower, buffer, bands, width, root, sides, defining⟩ :=
    AngularGeometry.exists_chartCut_with_source_controls rect
  refine ⟨G, start, det, weight, power, angle, mass, error, jet, logPower, buffer, ?_, ?_, width, root, defining⟩
  · intro sign j
    refine ⟨(bands sign j).1, sides sign j, fun z inside => ?_⟩
    have hit := I.restrictStart_domain_subset cut after ((bands sign j).2 inside)
    exact (blendAngularRooms_inside D E contours epsilon w controls continuous lateBand sign j z hit).1
  · intro sign j z sampled inside
    have hit := I.restrictStart_domain_subset cut after ((bands sign j).2 inside)
    exact (blendAngularRooms_inside D E contours epsilon w controls continuous lateBand sign j z hit).2 (full _ sampled)

#print axioms exists_chartGeometry_at_sample_range

end Hilbert16.CleanRoom
