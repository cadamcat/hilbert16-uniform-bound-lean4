import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.GoodUnique
import Hilbert16.PackageProofs.RetainedContours.Construction.PhaseRoot
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # Angles determined by individual points of a good collar -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.PackageProofs.RetainedContours

open Set Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}

/-- The quarter-width collar keeps the signed phase between zero and the
cosine zero. The angle determined by that phase is comparable to the
good contour's angle. Source: `02-flags.tex:581–597` and `03-separation.tex:114–146`. -/
theorem collar_phase_angle (H : PathEstimates P D N width start) (wide : 4 ≤ width)
    (G : AngularGeometry P) (det : ∀ sign j, G.determination sign j = D sign j)
    (sign : Bool) (j : Fin m) {z : ℂ} (member : z ∈ (G.room sign j).collar)
    (past : start < z.re) (geometryError : G.error.value z.re ≤ 1 / 2)
    (error : H.error.value z.re ≤ 1 / 2) (rateLarge : 1 ≤ P.rate j z.re)
    (half : G.epsilon j ≤ 1 / 2) :
    let t := signedHeight sign z
    let phase := th (D sign j) sign j z.re t
    let angle := P.rate j z.re * Real.cos phase
    0 < t ∧ |t| < width / P.rate j z.re ∧
      0 < phase ∧ phase < Real.pi / 2 ∧
      G.epsilon j / 2 ≤ angle ∧ angle ≤ 3 * G.epsilon j / 2 := by
  dsimp only
  let u := z.re
  let t := signedHeight sign z
  let g := (G.room sign j).good u
  let Λ := P.rate j u
  let θ := th (D sign j) sign j u
  have rate : 0 < Λ := zero_lt_one.trans_le rateLarge
  have early : G.commonStart < u := (G.common_start sign j) ▸ member.1.1
  obtain ⟨gPos, gBound, θgPos, θgBound, cosG⟩ := good_contour_facts G det sign j early geometryError
  have small := (G.room sign j).collar_small u member.1.1
  obtain ⟨lo, hi⟩ := abs_lt.mp member.2
  have tPos : 0 < t := by
    change -((G.room sign j).collarWidth u) < t - g at lo
    linarith only [lo, small.2, gPos]
  have tBound : t < width / Λ := by
    have near : t < (5 / 4 : ℝ) * g := by
      change t - g < (G.room sign j).collarWidth u at hi
      linarith only [hi, small.2]
    have budget : (5 / 4 : ℝ) * Real.pi < width := by linarith [Real.pi_lt_d2]
    refine near.trans ((mul_lt_mul_of_pos_left gBound (by norm_num)).trans ?_)
    rw [← mul_div_assoc]
    exact div_lt_div_of_pos_right budget rate
  have gWide : g < width / Λ := gBound.trans
    (div_lt_div_of_pos_right (Real.pi_lt_four.trans_le wide) rate)
  have target : t ∈ Ioo (-(width / Λ)) (width / Λ) :=
    ⟨by linarith only [tPos, div_pos (by linarith only [wide]) rate], tBound⟩
  have good : g ∈ Ioo (-(width / Λ)) (width / Λ) :=
    ⟨by linarith only [gPos, div_pos (by linarith only [wide]) rate], gWide⟩
  have diff : ∀ v ∈ Ioo (-(width / Λ)) (width / Λ), DifferentiableAt ℝ θ v := by
    intro v hv
    obtain ⟨d, hvd, _⟩ := th_speed H sign (le_refl j) past (abs_lt.mpr hv)
    exact hvd.differentiableAt
  have speed : ∀ v ∈ Ioo (-(width / Λ)) (width / Λ), ‖deriv θ v‖ ≤ 2 * Λ := by
    intro v hv
    obtain ⟨d, hvd, close⟩ := th_speed H sign (le_refl j) past (abs_lt.mpr hv)
    rw [hvd.deriv]
    rw [Real.norm_eq_abs]
    have b : H.error.value u * Λ ≤ Λ := by
      exact mul_le_of_le_one_left rate.le (error.trans (by norm_num))
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp close).1, b, rate],
      by linarith only [(abs_le.mp close).2, b, rate]⟩
  have gap := (convex_Ioo (-(width / Λ)) (width / Λ)).norm_image_sub_le_of_norm_deriv_le
    diff speed good target
  simp only [Real.norm_eq_abs] at gap
  have collar := G.collar_width_quarter sign j u member.1.1
  have widthPay : (2 * Λ) * |t - g| ≤ G.epsilon j / (2 * Λ) := by
    calc
      _ ≤ (2 * Λ) * (G.epsilon j / (4 * Λ ^ 2)) :=
        mul_le_mul_of_nonneg_left (member.2.le.trans collar) (by positivity)
      _ = _ := by field_simp [rate.ne']; ring
  have phaseGap := gap.trans widthPay
  have cosGap := (Real.abs_cos_sub_cos_le (θ t) (θ g)).trans phaseGap
  have baseline : Λ * Real.cos (θ g) = G.epsilon j := by
    change Real.cos (θ g) = G.epsilon j / Λ at cosG
    rw [cosG, ← mul_div_assoc, mul_div_cancel_left₀ _ rate.ne']
  have angleGap : |Λ * Real.cos (θ t) - G.epsilon j| ≤ G.epsilon j / 2 := by
    calc
      _ = |Λ * (Real.cos (θ t) - Real.cos (θ g))| := by rw [mul_sub, baseline]
      _ = Λ * |Real.cos (θ t) - Real.cos (θ g)| := by rw [abs_mul, abs_of_nonneg rate.le]
      _ ≤ Λ * (G.epsilon j / (2 * Λ)) := mul_le_mul_of_nonneg_left cosGap rate.le
      _ = _ := by field_simp [rate.ne']
  have angleBounds := abs_le.mp angleGap
  have angleLower : G.epsilon j / 2 ≤ Λ * Real.cos (θ t) := by linarith only [angleBounds.1]
  have θPos : 0 < θ t := by
    have span : 0 < width / Λ := div_pos (by linarith only [wide]) rate
    have h := (th_strictMonoOn H sign (le_refl j) past (error.trans_lt (by norm_num)))
      (show (0 : ℝ) ∈ Ioo (-(width / Λ)) (width / Λ) from ⟨neg_lt_zero.mpr span, span⟩)
      target tPos
    simpa only [θ, th_zero H (by linarith only [wide]) sign (le_refl j) past] using h
  have θLessPi : θ t ≤ Real.pi := by
    have smallAngle : G.epsilon j / (2 * Λ) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity : 0 < 2 * Λ)]
      linarith only [half, rateLarge]
    linarith only [(abs_le.mp phaseGap).2, smallAngle, θgBound, Real.pi_gt_d2]
  have θHalf : θ t < Real.pi / 2 := by
    by_contra! h
    have nonpositive : Real.cos (θ t) ≤ 0 := by
      simpa only [Real.cos_pi_div_two] using
        Real.cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ Real.pi / 2) θLessPi h
    exact (not_le_of_gt (G.epsilon_positive j)) (by nlinarith only [angleLower, rate, nonpositive])
  exact ⟨tPos, abs_lt.mpr target, θPos, θHalf, angleLower, by linarith only [angleBounds.2]⟩

/-- The phase and angle at a point determine its good-contour height.
Source: `02-flags.tex:581–597` and `03-separation.tex:141–147`. -/
theorem good_height_of_phase_angle (H : PathEstimates P D N width start) (wide : 4 ≤ width)
    (G : AngularGeometry P) (det : ∀ sign j, G.determination sign j = D sign j)
    (sign : Bool) (j : Fin m) {z : ℂ} (past : start < z.re) (geometryPast : G.commonStart < z.re)
    (geometryError : G.error.value z.re ≤ 1 / 2) (error : H.error.value z.re < 1)
    (height : |signedHeight sign z| < width / P.rate j z.re)
    (phase : th (D sign j) sign j z.re (signedHeight sign z) ∈ Ioo 0 (Real.pi / 2))
    (angle : G.epsilon j = P.rate j z.re * Real.cos (th (D sign j) sign j z.re (signedHeight sign z))) :
    (G.room sign j).good z.re = signedHeight sign z := by
  obtain ⟨goodPos, goodBound, phasePos, phaseBound, cosine⟩ :=
    good_contour_facts G det sign j geometryPast geometryError
  have rate : 0 < P.rate j z.re := (H.positive j z.re past).2
  have span : 0 < width / P.rate j z.re := div_pos (by linarith only [wide]) rate
  have sameCos : Real.cos (th (D sign j) sign j z.re ((G.room sign j).good z.re)) =
      Real.cos (th (D sign j) sign j z.re (signedHeight sign z)) := by
    rw [cosine, angle, mul_div_cancel_left₀ _ rate.ne']
  have samePhase := Real.injOn_cos ⟨phasePos.le, by linarith [Real.pi_pos]⟩
    ⟨phase.1.le, by linarith [phase.2, Real.pi_pos]⟩ sameCos
  have sameHeight := (th_strictMonoOn H sign (le_refl j) past error).injOn
    ⟨by linarith only [span, goodPos], goodBound.trans
      (div_lt_div_of_pos_right (Real.pi_lt_four.trans_le wide) rate)⟩
    (abs_lt.mp height) samePhase
  exact sameHeight

/-- A point at the height of the good contour lies in the band, collar, and fringe. -/
theorem _root_.Hilbert16.Blueprint.BandRoom.regions_of_good_height {sign : Bool} (B : BandRoom sign) {z : ℂ}
    (past : B.start < z.re) (height : B.good z.re = signedHeight sign z) :
    z ∈ B.belowSide ∧ z ∈ B.collar ∧ z ∈ B.fringe := by
  obtain ⟨lower, middle, upper⟩ := B.ordered z.re past
  have collar := B.collar_positive z.re past
  have side := B.side_positive z.re past
  have domain : z ∈ B.domain := ⟨past, by linarith only [lower, collar, height],
    by linarith only [middle, upper, collar, side, height]⟩
  have below : signedHeight sign z ≤ B.side z.re := by
    linarith only [middle, collar, side, height]
  refine ⟨⟨domain, below⟩, ⟨domain, ?_⟩, ⟨domain, ?_, below⟩⟩
  · change |signedHeight sign z - B.good z.re| < B.collarWidth z.re
    simpa only [height, sub_self, abs_zero] using collar
  · change B.good z.re - B.collarWidth z.re < signedHeight sign z
    linarith only [height, collar]

/-- Choosing the angle from the phase at a point puts it in the good collar. -/
theorem mem_collar_of_phase_angle (H : PathEstimates P D N width start) (wide : 4 ≤ width)
    (G : AngularGeometry P) (det : ∀ sign j, G.determination sign j = D sign j)
    (sign : Bool) (j : Fin m) {z : ℂ} (past : start < z.re) (geometryPast : G.commonStart < z.re)
    (geometryError : G.error.value z.re ≤ 1 / 2) (error : H.error.value z.re < 1)
    (height : |signedHeight sign z| < width / P.rate j z.re)
    (phase : th (D sign j) sign j z.re (signedHeight sign z) ∈ Ioo 0 (Real.pi / 2))
    (angle : G.epsilon j = P.rate j z.re * Real.cos (th (D sign j) sign j z.re (signedHeight sign z))) :
    z ∈ (G.room sign j).collar := by
  have roomPast : (G.room sign j).start < z.re := (G.common_start sign j).symm ▸ geometryPast
  exact ((G.room sign j).regions_of_good_height roomPast
    (good_height_of_phase_angle H wide G det sign j past geometryPast geometryError
      error height phase angle)).2.1

#print axioms collar_phase_angle
#print axioms good_height_of_phase_angle
#print axioms BandRoom.regions_of_good_height
#print axioms mem_collar_of_phase_angle

end Hilbert16.PackageProofs.RetainedContours
