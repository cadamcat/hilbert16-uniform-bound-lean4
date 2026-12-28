import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.AngularControlsDomainRestriction
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.GoodFringePoint
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Gap control from an actual good-contour read -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.FlagContours
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- At the original good contour the later real part controls its relative
real scale times the preceding rate gap. This recovers a uniform real
scale separation from the original family's common good-collar bound.
Source: `02-flags.tex:389–404,581–619,636–657`. -/
theorem goodPoint_realGap_exp_le_error (T : PacketTest F n b R) {j l : Fin m}
    (ordered : j < l) {u : ℝ} (late : T.workingAnchor - R.backstep < u)
    (small : T.geometry.error.value u ≤ 1 / 2)
    (goodSmall : T.geometry.epsilon j / T.path.rate j u ≤ 1 / 2)
    (gapOne : 1 ≤ T.path.referenceLog j u - T.path.referenceLog l u) :
    Real.exp (T.path.referenceLog l u - T.path.referenceLog j u) ≤
      16 * Real.exp 1 * T.geometry.constant * T.geometry.error.value u := by
  let G := T.geometry
  let B := G.room true j
  let D := G.determination true j
  let v := B.good u
  let z := atHeight true u v
  let z₀ := D.logarithm j z
  let z₁ := D.logarithm l z
  let a := T.path.rate j u
  let c := T.path.rate l u
  let f := T.path.referenceLog j u
  let g := T.path.referenceLog l u
  let η := G.error.value u
  have starts : B.start < u := ((T.geometry.common_start true j).trans T.geometry_backstep).trans_lt late
  have vPos : 0 < v := (B.collar_small u starts).1
  obtain ⟨hre, fringe, _, _⟩ := goodPointAfter T true j starts
  have realPart : z.re = u := hre
  have imagPart : z.im = v := by simp [z, atHeight, lateralSign]
  have height : signedHeight true z = v := by simp [z, signedHeight_atHeight]
  have inside : z ∈ B.domain := fringe.1
  have collar : z ∈ B.collar := by
    refine ⟨inside, ?_⟩
    rw [realPart, height]
    simpa only [v, sub_self, abs_zero] using B.collar_positive u starts
  have goodAngle : 0 < z₀.im ∧ z₀.im < Real.pi / 2 := by
    simpa [z₀, z, v, B, D, lateralSign] using G.good_phase true j u starts
  have cosSmall : Real.cos z₀.im ≤ 1 / 2 :=
    (G.good_equation true j u starts).trans_le goodSmall
  have goodHeight : 1 / 2 ≤ z₀.im := by
    have gap := Real.abs_cos_sub_cos_le 0 z₀.im
    rw [Real.cos_zero, abs_of_nonneg (by linarith only [cosSmall]),
      zero_sub, abs_neg, abs_of_pos goodAngle.1] at gap
    linarith only [gap, cosSmall]
  have aPos : 0 < a := G.rates_positive true j u starts
  have cPos : 0 < c := G.rates_positive true l u
    (((T.geometry.common_start true l).trans T.geometry_backstep).trans_lt late)
  have rateGap : 0 < a - c := sub_pos.mpr (G.real_rate_order true j j l u starts ordered)
  have phase₀ := G.angular_imaginary true j j z le_rfl inside
  have phase₁ := G.angular_imaginary true j l z ordered.le inside
  have separation := G.angular_gap true j j l z le_rfl ordered inside
  rw [realPart, imagPart] at phase₀ phase₁ separation
  change |z₀.im - v * a| ≤ η * |v| * a at phase₀
  change |z₁.im - v * c| ≤ η * |v| * c at phase₁
  change |(z₀ - z₁).im - v * (a - c)| ≤ η * |v| * (a - c) at separation
  rw [abs_of_pos vPos] at phase₀ phase₁ separation
  rw [Complex.sub_im] at separation
  have scale₀ := mul_le_mul_of_nonneg_right small (mul_nonneg vPos.le aPos.le)
  have scale₁ := mul_le_mul_of_nonneg_right small (mul_nonneg vPos.le cPos.le)
  have scaleGap := mul_le_mul_of_nonneg_right small (mul_nonneg vPos.le rateGap.le)
  have heightPaid : 1 / 4 ≤ v * a := by
    linarith only [goodHeight, (abs_le.mp phase₀).2, scale₀, (mul_pos vPos aPos).le]
  have θNonnegative : 0 ≤ z₁.im := by
    linarith only [(abs_le.mp phase₁).1, scale₁, (mul_pos vPos cPos).le]
  have phaseGap : v * (a - c) / 2 ≤ z₀.im - z₁.im := by
    linarith only [(abs_le.mp separation).1, scaleGap]
  have distanceNonnegative : 0 ≤ Real.pi / 2 - z₁.im := by
    linarith only [phaseGap, goodAngle.2, (mul_pos vPos rateGap).le]
  have sinBound := Real.mul_le_sin distanceNonnegative
    (by linarith only [θNonnegative] : Real.pi / 2 - z₁.im ≤ Real.pi / 2)
  rw [Real.sin_pi_div_two_sub] at sinBound
  have piBound : (1 / 2 : ℝ) ≤ 2 / Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith only [Real.pi_lt_four])
  have cosine : v * (a - c) / 4 ≤ Real.cos z₁.im := by
    have paid := mul_le_mul_of_nonneg_right piBound distanceNonnegative
    linarith only [goodAngle.2, phaseGap, paid, sinBound]
  have near := (abs_le.mp (G.angular_real true j l z ordered.le inside)).1
  rw [realPart] at near
  change -η ≤ z₁.re - g at near
  have scale : Real.exp (g - 1) ≤ Real.exp z₁.re := Real.exp_le_exp.mpr
    (by linarith only [near, small])
  have laterCost := G.later_join_cost true j l z ordered collar
  rw [realPart] at laterCost
  change |(Complex.exp z₁).re| ≤ η * (Real.exp f / a) at laterCost
  have lower : Real.exp (g - 1) * (v * (a - c) / 4) ≤ η * (Real.exp f / a) := calc
    _ ≤ Real.exp z₁.re * Real.cos z₁.im := mul_le_mul scale cosine (by positivity) (Real.exp_pos _).le
    _ = (Complex.exp z₁).re := (Complex.exp_re _).symm
    _ ≤ _ := (le_abs_self _).trans laterCost
  have paid : (Real.exp (g - 1) * (v * (a - c) / 4)) * a ≤ η * Real.exp f := calc
    _ ≤ (η * (Real.exp f / a)) * a := mul_le_mul_of_nonneg_right lower aPos.le
    _ = _ := by rw [mul_assoc, div_mul_cancel₀ _ aPos.ne']
  have grow := mul_le_mul_of_nonneg_right heightPaid (show 0 ≤ Real.exp (g - 1) * (a - c) / 4 by positivity)
  have numerator : Real.exp (g - 1) * (a - c) ≤ 16 * η * Real.exp f := by
    nlinarith only [paid, grow]
  have gapCost : (f - g) / G.constant ≤ a - c := (G.real_gap_bounds true j j l u starts ordered).1
  have inv : 1 / G.constant ≤ a - c :=
    (div_le_div_of_nonneg_right gapOne G.constant_positive.le).trans gapCost
  have rescale := mul_le_mul_of_nonneg_left inv (Real.exp_pos (g - 1)).le
  have overall : Real.exp (g - 1) ≤ 16 * G.constant * η * Real.exp f := by
    have h := rescale.trans numerator
    rw [mul_one_div, div_le_iff₀ G.constant_positive] at h
    linarith only [h]
  have combine := mul_le_mul_of_nonneg_right overall (Real.exp_pos (1 - f)).le
  rw [← Real.exp_add, show g - 1 + (1 - f) = g - f by ring] at combine
  calc
    _ ≤ 16 * G.constant * η * Real.exp f * Real.exp (1 - f) := combine
    _ = _ := by
      rw [mul_assoc (16 * G.constant * η), ← Real.exp_add, show f + (1 - f) = 1 by ring]
      ring

/-- The original common collar error controls its forward real scale
ratios after a finite numerical cutoff. The old good contour is read
at the same ready column. Source: `02-flags.tex:581–619,636–657`;
`04-calculus.tex:46–77`. -/
theorem controlledFamily_realGap_exp_le_error (A : ControlledPacketTests F b R ι)
    {j l : Fin m} (order : j < l) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ a t, (A.test a).workingAnchor - R.backstep < t → H.Ready (A.test a).path t →
        Real.exp ((A.test a).path.referenceLog l t - (A.test a).path.referenceLog j t) ≤
          16 * Real.exp 1 * A.commonBound * A.geometry_error.value t := by
  obtain ⟨clock, small⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  let last : Fin m := ⟨m - 1, by have := j.isLt; omega⟩
  let clockFloor : RateExpression m × ℝ := (.logarithm last, Real.exp clock)
  let speedFloor : RateExpression m × ℝ := (.speed j, 2 * R.maximumJoinEpsilon j)
  let gapFloor : RateExpression m × ℝ :=
    (.add (.logarithm j) (.mul (.constant (-1)) (.logarithm l)), 1)
  let H : RateThreshold m := ⟨[clockFloor, speedFloor, gapFloor]⟩
  refine ⟨H, ?_, ?_⟩
  · intro test mem
    simp only [H, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact Or.inl ⟨last, rfl⟩
    · exact Or.inr (Or.inl ⟨j, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, l, order, rfl⟩))
  intro a t late ready
  let T := A.test a
  let G := T.geometry
  have room : (G.room true j).start < t := ((T.geometry.common_start true j).trans T.geometry_backstep).trans_lt late
  have started : T.path.start < t := G.path_start.trans_lt ((G.common_start true j) ▸ room)
  have lastEq : last = T.path.smallestNode := by
    apply Fin.ext
    have := T.path.smallest_last
    dsimp only [last]
    omega
  have reach : Real.exp clock ≤ T.path.referenceLog last t := ready clockFloor (by simp [H])
  rw [lastEq, T.path.smallest_log t started] at reach
  have control : G.error.value t ≤ 1 / 2 :=
    (A.geometry_error_bound a t late.le).trans (small t (Real.exp_le_exp.mp reach)).le
  have speed : 2 * R.maximumJoinEpsilon j ≤ T.path.rate j t := ready speedFloor (by simp [H])
  have goodSmall : G.epsilon j / T.path.rate j t ≤ 1 / 2 := by
    apply (div_le_iff₀ (G.rates_positive true j t room)).mpr
    linarith only [speed, T.join_epsilon_guard j]
  have gapOne : 1 ≤ T.path.referenceLog j t - T.path.referenceLog l t := by
    simpa only [gapFloor, RateExpression.eval, neg_one_mul, sub_eq_add_neg] using ready gapFloor (by simp [H])
  refine (goodPoint_realGap_exp_le_error T order late control goodSmall gapOne).trans ?_
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (A.geometry_bound a) (by positivity))
    (A.geometry_error_bound a t late.le) (G.error.nonnegative t)
    (by positivity [A.commonBound_positive])

#print axioms goodPoint_realGap_exp_le_error
#print axioms controlledFamily_realGap_exp_le_error

end Hilbert16.CleanRoom
