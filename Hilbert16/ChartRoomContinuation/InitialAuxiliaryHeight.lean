import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.GoodPhase
/-! # The auxiliary good height for an entering-collar sample -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.Separation

private theorem tan_sub_lower {x y : ℝ} (nonnegative : 0 ≤ x) (order : x < y)
    (beforePole : y < Real.pi / 2) : y - x ≤ Real.tan y - Real.tan x := by
  have inStrip (t : ℝ) (ht : t ∈ Icc x y) : t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨(neg_lt_zero.mpr (half_pos Real.pi_pos)).trans_le (nonnegative.trans ht.1),
      ht.2.trans_lt beforePole⟩
  have derivative (t : ℝ) (ht : t ∈ Icc x y) := Real.hasDerivAt_tan_of_mem_Ioo (inStrip t ht)
  have continuous : ContinuousOn Real.tan (Icc x y) := fun t ht =>
    (derivative t ht).continuousAt.continuousWithinAt
  have differentiable : DifferentiableOn ℝ Real.tan (Ioo x y) := fun t ht =>
    (derivative t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
  obtain ⟨t, ht, slope⟩ := exists_deriv_eq_slope Real.tan order continuous differentiable
  rw [(derivative t (Ioo_subset_Icc_self ht)).deriv] at slope
  have cosPositive := Real.cos_pos_of_mem_Ioo (inStrip t (Ioo_subset_Icc_self ht))
  have oneLe : 1 ≤ 1 / Real.cos t ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos cosPositive)).mpr
    simpa only [one_mul] using Real.cos_sq_le_one t
  simpa only [one_mul] using (le_div_iff₀ (sub_pos.mpr order)).mp (oneLe.trans_eq slope)

/-- At nonnegative heights before the tangent pole, the squared tangent
separation controls the height gap times the larger height.
Source `04-calculus.tex:695–745`. -/
theorem initialTan_sq_sub_ge_height_gap {a s v : ℝ} (aPositive : 0 < a)
    (side : 0 ≤ s) (above : s < v) (pole : a * v < Real.pi / 2) :
    a ^ 2 * v * (v - s) ≤ Real.tan (a * v) ^ 2 - Real.tan (a * s) ^ 2 := by
  have asNonnegative := mul_nonneg aPositive.le side
  have avNonnegative := mul_nonneg aPositive.le (side.trans above.le)
  have order := mul_lt_mul_of_pos_left above aPositive
  have tangentGap := tan_sub_lower asNonnegative order pole
  have tangentSum : a * v ≤ Real.tan (a * v) + Real.tan (a * s) :=
    (Real.le_tan avNonnegative pole).trans
      (le_add_of_nonneg_right (asNonnegative.trans (Real.le_tan asNonnegative (order.trans pole))))
  calc
    _ = (a * v - a * s) * (a * v) := by ring
    _ ≤ (Real.tan (a * v) - Real.tan (a * s)) * (Real.tan (a * v) + Real.tan (a * s)) :=
      mul_le_mul tangentGap tangentSum avNonnegative ((sub_nonneg.mpr order.le).trans tangentGap)
    _ = _ := by ring

/-- In the lower half of an entering collar the actual good point is an
auxiliary interpolation target separated from the sample. In particular
the difference of the squared real tangents is bounded below by a common
positive multiple of the cube of the good height.
Source: `02-flags.tex:581–619`, `04-calculus.tex:695–712,729–745,795–812`. -/
theorem initialBand_auxiliary_good_separation
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) {θ a : ℝ} (θPositive : 0 < θ)
    (angleLower : ∀ i j, θ ≤ (A.test i).geometry.epsilon j) (aPositive : 0 < a) :
    ∃ η : ℝ, 0 < η ∧ ∀ i sign j (u v : ℝ),
      ((A.test i).geometry.room sign j).start < u →
      let room := (A.test i).geometry.room sign j
      let g := room.good u
      g - room.collarWidth u ≤ v → v ≤ g - room.collarWidth u / 2 →
      a * g < Real.pi / 2 →
      atHeight sign u v ∈ room.domain ∧ atHeight sign u g ∈ room.domain ∧
        3 / 4 * g < v ∧ v < g ∧ η * g ^ 3 ≤ Real.tan (a * g) ^ 2 - Real.tan (a * v) ^ 2 := by
  let B := A.commonBound
  have Bpos : 0 < B := A.commonBound_positive
  let η := a ^ 2 * (θ / (2 * B ^ 3))
  have ηPositive : 0 < η := mul_pos (sq_pos_of_pos aPositive) (div_pos θPositive (by positivity))
  refine ⟨η, ηPositive, ?_⟩
  intro i sign j u v late room g below above pole
  let G := (A.test i).geometry
  let rate := (A.test i).path.rate j u
  let c := room.collarWidth u
  have ratePositive : 0 < rate := G.rates_positive sign j u late
  have small : 0 < g ∧ c < g / 4 := room.collar_small u late
  have cpos : 0 < c := room.collar_positive u late
  have vLarge : 3 / 4 * g < v := by
    change g - c ≤ v at below
    linarith [small.2]
  have vPos : 0 < v := (mul_pos (by norm_num) small.1).trans vLarge
  have vLt : v < g := by
    change v ≤ g - c / 2 at above
    linarith
  have goodInside : atHeight sign u g ∈ room.domain := good_height_mem_band room late
  have goodRange := (atHeight_mem_band_iff _ _ _).mp goodInside
  have lower := (room.ordered u late).1.trans_le below
  have sampleInside : atHeight sign u v ∈ room.domain :=
    (atHeight_mem_band_iff _ _ _).mpr ⟨late, lower, vLt.trans goodRange.2.2⟩
  refine ⟨sampleInside, goodInside, vLarge, vLt, ?_⟩
  have widthAngle := G.angular_width sign j (atHeight sign u g) goodInside
  rw [atHeight_re, atHeight_im] at widthAngle
  have heightBound : g ≤ B / rate := by
    have h : |lateralSign sign * g| = g := by
      cases sign <;> simp [lateralSign, abs_of_pos small.1]
    rw [h] at widthAngle
    exact widthAngle.trans (div_le_div_of_nonneg_right (A.geometry_bound i) ratePositive.le)
  have widthBound : θ / (B * rate ^ 2) ≤ c := by
    have widerDenominator : G.constant * rate ^ 2 ≤ B * rate ^ 2 :=
      mul_le_mul_of_nonneg_right (A.geometry_bound i) (sq_nonneg rate)
    have positiveDenominator : 0 < G.constant * rate ^ 2 :=
      mul_pos G.constant_positive (sq_pos_of_pos ratePositive)
    exact ((div_le_div_of_nonneg_left θPositive.le positiveDenominator widerDenominator).trans
      (div_le_div_of_nonneg_right (angleLower i j) positiveDenominator.le)).trans
      (G.collar_width_lower sign j u late)
  have heightSq := pow_le_pow_left₀ (mul_nonneg small.1.le ratePositive.le)
    ((le_div_iff₀ ratePositive).mp heightBound) 2
  have margin : θ * g ^ 2 ≤ c * B ^ 3 := by
    have h := (div_le_iff₀ (by positivity : 0 < B * rate ^ 2)).mp widthBound
    calc
      _ ≤ (c * (B * rate ^ 2)) * g ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg g)
      _ = c * B * (g * rate) ^ 2 := by ring
      _ ≤ c * B * B ^ 2 := mul_le_mul_of_nonneg_left heightSq (mul_nonneg cpos.le Bpos.le)
      _ = _ := by ring
  have displacement : θ / (2 * B ^ 3) * g ^ 2 ≤ g - v := by
    have h₁ : θ * g ^ 2 / (2 * B ^ 3) ≤ c / 2 := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * B ^ 3)).mpr
      convert margin using 1
      ring
    rw [div_mul_eq_mul_div]
    exact h₁.trans (by linarith only [above])
  have av : 0 ≤ a * v := mul_nonneg aPositive.le vPos.le
  have ag : a * v < a * g := mul_lt_mul_of_pos_left vLt aPositive
  have tangentGap := tan_sub_lower av ag pole
  have tangentSum : a * g ≤ Real.tan (a * g) + Real.tan (a * v) :=
    (Real.le_tan (mul_nonneg aPositive.le small.1.le) pole).trans
      (le_add_of_nonneg_right (av.trans (Real.le_tan av (ag.trans pole))))
  have tangentGapBound : a * (θ / (2 * B ^ 3) * g ^ 2) ≤ Real.tan (a * g) - Real.tan (a * v) :=
    ((mul_le_mul_of_nonneg_left displacement aPositive.le).trans_eq (mul_sub _ _ _)).trans tangentGap
  calc
    η * g ^ 3 = (a * (θ / (2 * B ^ 3) * g ^ 2)) * (a * g) := by dsimp [η]; ring
    _ ≤ (Real.tan (a * g) - Real.tan (a * v)) * (Real.tan (a * g) + Real.tan (a * v)) :=
      mul_le_mul tangentGapBound tangentSum (mul_nonneg aPositive.le small.1.le)
        ((sub_nonneg.mpr ag.le).trans tangentGap)
    _ = _ := by ring

#print axioms initialTan_sq_sub_ge_height_gap
#print axioms initialBand_auxiliary_good_separation

end Hilbert16.FramePolynomial.ChartRoomAssembly
