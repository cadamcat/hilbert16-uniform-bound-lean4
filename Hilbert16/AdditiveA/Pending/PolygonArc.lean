import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
/-! # Arcs and the inner obstacle in a lateral polygon -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private lemma polygon_norm_lower_bound (G : AdditiveLateralGeometry) (upper : Bool)
    {q R : ℝ} (hq : 1 < q) {w : ℂ}
    (hw : w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper) :
    G.obstacle * q / 2 ≤ ‖w‖ := by
  have hq0 : 0 < q := by linarith [G.threshold_large]
  have hOq : 0 < G.obstacle * q := mul_pos G.obstacle_positive hq0
  have hw' : -G.factor * R < w.re ∧ w.re < G.factor * R ∧
      |w.im| < G.slope * (G.factor * R - |w.re|) ∧
      G.obstacle * q - G.tilt * |w.re| < (if upper then w.im else -w.im) := by
    simpa [additivePolygon] using hw
  by_cases hre : G.obstacle * q / 2 ≤ |w.re|
  · exact hre.trans (Complex.abs_re_le_norm w)
  · have hre' : |w.re| < G.obstacle * q / 2 := lt_of_not_ge hre
    have htilt1 : G.tilt < 1 := by linarith [G.tilt_small]
    have hprod : G.tilt * |w.re| < G.obstacle * q / 2 := by
      calc
        G.tilt * |w.re| ≤ 1 * |w.re| :=
          mul_le_mul_of_nonneg_right htilt1.le (abs_nonneg w.re)
        _ < 1 * (G.obstacle * q / 2) :=
          mul_lt_mul_of_pos_left hre' (by norm_num)
        _ = G.obstacle * q / 2 := by ring
    have hside : G.obstacle * q / 2 < (if upper then w.im else -w.im) := by
      exact lt_trans (by nlinarith [hprod]) hw'.2.2.2
    have hsideIm : (if upper then w.im else -w.im) ≤ |w.im| := by
      cases upper with
      | false => exact neg_le_abs _
      | true => exact le_abs_self _
    exact (le_of_lt hside).trans (hsideIm.trans (Complex.abs_im_le_norm w))

private lemma conjugate_polygon_iff (G : AdditiveLateralGeometry) {q R : ℝ} (w : ℂ) :
    (starRingEnd ℂ) w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R true ↔
      w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R false := by
  simp [additivePolygon, Complex.conj_re, Complex.conj_im]

private def circleArcPoint (ρ α : ℝ) : ℂ :=
  (ρ : ℂ) * Complex.exp ((α : ℂ) * Complex.I)

private lemma circleArcPoint_re (ρ α : ℝ) :
    (circleArcPoint ρ α).re = ρ * Real.cos α := by
  rw [circleArcPoint, Complex.exp_mul_I]
  simp [Complex.mul_re, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im]

private lemma circleArcPoint_im (ρ α : ℝ) :
    (circleArcPoint ρ α).im = ρ * Real.sin α := by
  rw [circleArcPoint, Complex.exp_mul_I]
  simp [Complex.mul_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im]

private lemma circleArcPoint_norm {ρ α : ℝ} (hρ : 0 ≤ ρ) :
    ‖circleArcPoint ρ α‖ = ρ := by
  simp [circleArcPoint, norm_mul, Real.norm_eq_abs, abs_of_nonneg hρ]

private lemma circleArcPoint_conj (ρ α : ℝ) :
    (starRingEnd ℂ) (circleArcPoint ρ α) = circleArcPoint ρ (-α) := by
  have harg : (starRingEnd ℂ) ((α : ℂ) * Complex.I) = ((-α : ℝ) : ℂ) * Complex.I := by
    simp
  simp only [circleArcPoint, map_mul]
  rw [← Complex.exp_conj, harg]
  rw [Complex.conj_ofReal]

private lemma exp_arg_add_two_pi (α : ℝ) :
    Complex.exp (((α + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((α : ℂ) * Complex.I) := by
  have hcast : ((α + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
      (α : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
    push_cast
    ring
  rw [hcast, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma upper_circle_obstacle (G : AdditiveLateralGeometry) {q ρ : ℝ} {z : ℂ}
    (hq : 0 < q) (hρ : 2 * q ≤ ρ) (hzρ : ‖z‖ = ρ) (hzIm : 0 ≤ z.im) :
    G.obstacle * q - G.tilt * |z.re| < z.im := by
  by_cases him0 : z.im = 0
  · have hnormle := Complex.norm_le_abs_re_add_abs_im z
    rw [him0, abs_zero, hzρ] at hnormle
    simp at hnormle
    have hlarge : 2 * q ≤ |z.re| := hρ.trans hnormle
    have hprod : G.obstacle * q < G.tilt * |z.re| := by
      have h1 : G.obstacle * q < (G.tilt / 4) * q :=
        mul_lt_mul_of_pos_right G.obstacle_small hq
      have h2 : (G.tilt / 4) * q ≤ G.tilt * |z.re| := by
        calc
          (G.tilt / 4) * q = (G.tilt * q) / 4 := by ring
          _ ≤ G.tilt * q := div_le_self (mul_nonneg G.tilt_positive.le hq.le) (by norm_num)
          _ ≤ G.tilt * |z.re| := by nlinarith [G.tilt_positive.le, hlarge]
      linarith
    linarith
  · have himpos : 0 < z.im := by
      by_contra h
      have hz : z.im = 0 := le_antisymm (not_lt.mp h) hzIm
      exact him0 hz
    by_cases hlarge : G.obstacle * q ≤ G.tilt * |z.re|
    · linarith
    · have hsmall : G.tilt * |z.re| < G.obstacle * q := lt_of_not_ge hlarge
      have hx₁ : |z.re| < (G.obstacle * q) / G.tilt := by
        apply (lt_div_iff₀ G.tilt_positive).2
        simpa [mul_comm] using hsmall
      have hratio : (G.obstacle * q) / G.tilt < q / 4 := by
        apply (div_lt_iff₀ G.tilt_positive).2
        calc
          G.obstacle * q < (G.tilt / 4) * q :=
            mul_lt_mul_of_pos_right G.obstacle_small hq
          _ = (q / 4) * G.tilt := by ring
      have hx : |z.re| < q / 4 := hx₁.trans hratio
      have hnormle := Complex.norm_le_abs_re_add_abs_im z
      rw [abs_of_nonneg hzIm, hzρ] at hnormle
      have hqim : q < z.im := by nlinarith
      have hobstacle : G.obstacle * q < q := by
        have ho : G.obstacle < 1 := by nlinarith [G.obstacle_small, G.tilt_small]
        exact (mul_lt_mul_of_pos_right ho hq).trans_eq (by ring)
      calc
        G.obstacle * q - G.tilt * |z.re| ≤ G.obstacle * q := by
          nlinarith [mul_nonneg G.tilt_positive.le (abs_nonneg z.re)]
        _ < q := hobstacle
        _ < z.im := hqim

private lemma upper_circle_outer (G : AdditiveLateralGeometry) {q R ρ : ℝ} {z : ℂ}
    (hq : 0 < q) (hR : 4 * q < R) (hρhi : ρ ≤ 2 * R)
    (hzρ : ‖z‖ = ρ) :
    -G.factor * R < z.re ∧ z.re < G.factor * R ∧
      |z.im| < G.slope * (G.factor * R - |z.re|) := by
  have hRpos : 0 < R := by nlinarith
  have hfactor : 8 * R < G.factor * R := mul_lt_mul_of_pos_right G.factor_large hRpos
  have hρfactor : ρ < G.factor * R := by nlinarith [hρhi, hfactor]
  have hρnonneg : 0 ≤ ρ := by rw [← hzρ]; positivity
  have hre : |z.re| ≤ ρ := by simpa [hzρ] using Complex.abs_re_le_norm z
  have him : |z.im| ≤ ρ := by simpa [hzρ] using Complex.abs_im_le_norm z
  have hsum : ρ + |z.re| < G.factor * R := by
    calc
      ρ + |z.re| ≤ 2 * ρ := by nlinarith [hre]
      _ ≤ 4 * R := by nlinarith [hρhi]
      _ < G.factor * R := by linarith
  have hgap : ρ < G.factor * R - |z.re| := by linarith
  have hgapPos : 0 < G.factor * R - |z.re| := by linarith
  have hdiamond : ρ < G.slope * (G.factor * R - |z.re|) := by
    have hsloped := mul_lt_mul_of_pos_right G.slope_large hgapPos
    linarith
  have hreB : -ρ ≤ z.re ∧ z.re ≤ ρ := abs_le.mp hre
  refine ⟨?_, ?_, ?_⟩
  · linarith [hρfactor, hreB.1]
  · linarith [hρfactor, hreB.2]
  · exact lt_of_le_of_lt him hdiamond

private lemma upper_circle_arc_mem (G : AdditiveLateralGeometry) {q R ρ : ℝ}
    (hq : 1 < q) (hR : 4 * q < R) (hρ : 0 ≤ ρ) (hρlo : 2 * q ≤ ρ)
    (hρhi : ρ ≤ 2 * R) {w : ℂ}
    (hw : w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R true)
    (φ : ℝ) (hφlo : -(Real.pi / 2) ≤ φ) (hφhi : φ ≤ 5 * Real.pi / 4)
    (hend : w = circleArcPoint ρ φ) :
    ∀ θ ∈ Icc (0 : ℝ) 1,
      circleArcPoint ρ (θ * φ) ∈
        additivePolygon G.factor G.slope G.obstacle G.tilt q R true := by
  have hq0 : 0 < q := by linarith [G.threshold_large]
  have hqobs : 0 < G.obstacle * q := mul_pos G.obstacle_positive hq0
  have hw' : -G.factor * R < w.re ∧ w.re < G.factor * R ∧
      |w.im| < G.slope * (G.factor * R - |w.re|) ∧
      G.obstacle * q - G.tilt * |w.re| < w.im := by
    simpa [additivePolygon] using hw
  intro θ hθ
  have hθ0 : 0 ≤ θ := hθ.1
  have hθ1 : θ ≤ 1 := hθ.2
  let α : ℝ := θ * φ
  let z : ℂ := circleArcPoint ρ α
  have hzρ : ‖z‖ = ρ := circleArcPoint_norm hρ
  have houter := upper_circle_outer G hq0 hR hρhi hzρ
  have hzre : z.re = ρ * Real.cos α := circleArcPoint_re ρ α
  have hzim : z.im = ρ * Real.sin α := circleArcPoint_im ρ α
  have hwre : w.re = ρ * Real.cos φ := by rw [hend]; exact circleArcPoint_re ρ φ
  have hwim : w.im = ρ * Real.sin φ := by rw [hend]; exact circleArcPoint_im ρ φ
  have hαobs : G.obstacle * q - G.tilt * |z.re| < z.im := by
    by_cases hφneg : φ < 0
    · have hφα : φ ≤ α := by
        have hprod : 0 ≤ (1 - θ) * (-φ) :=
          mul_nonneg (by linarith) (by linarith)
        dsimp [α]
        nlinarith [hprod]
      have hα0 : α ≤ 0 := by
        dsimp [α]
        exact mul_nonpos_of_nonneg_of_nonpos hθ0 (le_of_lt hφneg)
      have hαlo : -(Real.pi / 2) ≤ α := hφlo.trans hφα
      have hαhi : α ≤ Real.pi / 2 := by linarith
      have hsin : Real.sin φ ≤ Real.sin α :=
        Real.sin_le_sin_of_le_of_le_pi_div_two hφlo hαhi hφα
      have hcos : Real.cos φ ≤ Real.cos α := by
        have hc := Real.cos_le_cos_of_nonneg_of_le_pi
          (show 0 ≤ -α by linarith) (show -φ ≤ Real.pi by linarith [Real.pi_pos])
          (show -α ≤ -φ by linarith)
        simpa only [Real.cos_neg] using hc
      have hcφ : 0 ≤ Real.cos φ :=
        Real.cos_nonneg_of_mem_Icc ⟨hφlo, by linarith⟩
      have hcα : 0 ≤ Real.cos α :=
        Real.cos_nonneg_of_mem_Icc ⟨hαlo, hαhi⟩
      have habs : |w.re| ≤ |z.re| := by
        rw [hwre, hzre, abs_of_nonneg (mul_nonneg hρ hcφ),
          abs_of_nonneg (mul_nonneg hρ hcα)]
        exact mul_le_mul_of_nonneg_left hcos hρ
      have him : w.im ≤ z.im := by
        rw [hwim, hzim]
        exact mul_le_mul_of_nonneg_left hsin hρ
      have hthreshold : G.obstacle * q - G.tilt * |z.re| ≤
          G.obstacle * q - G.tilt * |w.re| := by
        have := mul_le_mul_of_nonneg_left habs G.tilt_positive.le
        linarith
      exact lt_of_le_of_lt hthreshold (lt_of_lt_of_le hw'.2.2.2 him)
    · have hφ0 : 0 ≤ φ := le_of_not_gt hφneg
      have hα0 : 0 ≤ α := by dsimp [α]; exact mul_nonneg hθ0 hφ0
      have hαφ : α ≤ φ := by
        dsimp [α]
        simpa using mul_le_mul_of_nonneg_right hθ1 hφ0
      by_cases hφtail : Real.pi < φ
      · by_cases hαtail : Real.pi < α
        · let β : ℝ := α - Real.pi
          let δ : ℝ := φ - Real.pi
          have hβ0 : 0 ≤ β := by dsimp [β]; linarith
          have hβδ : β ≤ δ := by dsimp [β, δ]; linarith
          have hδquarter : δ ≤ Real.pi / 4 := by dsimp [δ]; linarith [hφhi]
          have hβquarter : β ≤ Real.pi / 4 := hβδ.trans hδquarter
          have hβhalf : β ≤ Real.pi / 2 := by linarith [hβquarter]
          have hδhalf : δ ≤ Real.pi / 2 := by linarith [hδquarter]
          have hcosβ : 0 ≤ Real.cos β :=
            Real.cos_nonneg_of_mem_Icc ⟨by linarith, hβhalf⟩
          have hcosδ : 0 ≤ Real.cos δ :=
            Real.cos_nonneg_of_mem_Icc ⟨by linarith, hδhalf⟩
          have hcosCmp : Real.cos δ ≤ Real.cos β :=
            Real.cos_le_cos_of_nonneg_of_le_pi hβ0 (by linarith [Real.pi_pos]) hβδ
          have hsinCmp : Real.sin β ≤ Real.sin δ :=
            Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hδhalf hβδ
          have hcosα : Real.cos α = -Real.cos β := by
            rw [show α = β + Real.pi by dsimp [β]; ring, Real.cos_add_pi]
          have hcosφ : Real.cos φ = -Real.cos δ := by
            rw [show φ = δ + Real.pi by dsimp [δ]; ring, Real.cos_add_pi]
          have hsinα : Real.sin α = -Real.sin β := by
            rw [show α = β + Real.pi by dsimp [β]; ring, Real.sin_add_pi]
          have hsinφ : Real.sin φ = -Real.sin δ := by
            rw [show φ = δ + Real.pi by dsimp [δ]; ring, Real.sin_add_pi]
          have hcos : Real.cos α ≤ Real.cos φ := by rw [hcosα, hcosφ]; linarith
          have hcα : Real.cos α ≤ 0 := by rw [hcosα]; linarith
          have hcφ : Real.cos φ ≤ 0 := by rw [hcosφ]; linarith
          have habs : |w.re| ≤ |z.re| := by
            rw [hwre, hzre, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hρ hcφ),
              abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hρ hcα)]
            nlinarith [mul_le_mul_of_nonneg_left hcos hρ]
          have him : w.im ≤ z.im := by
            rw [hwim, hzim, hsinα, hsinφ]
            nlinarith [mul_le_mul_of_nonneg_left hsinCmp hρ]
          have hthreshold : G.obstacle * q - G.tilt * |z.re| ≤
              G.obstacle * q - G.tilt * |w.re| := by
            have := mul_le_mul_of_nonneg_left habs G.tilt_positive.le
            linarith
          exact lt_of_le_of_lt hthreshold (lt_of_lt_of_le hw'.2.2.2 him)
        · have hαpi : α ≤ Real.pi := le_of_not_gt hαtail
          have hsin : 0 ≤ Real.sin α :=
            Real.sin_nonneg_of_mem_Icc ⟨hα0, hαpi⟩
          have himnonneg : 0 ≤ z.im := by rw [hzim]; exact mul_nonneg hρ hsin
          exact upper_circle_obstacle G hq0 hρlo hzρ himnonneg
      · have hφpi : φ ≤ Real.pi := le_of_not_gt hφtail
        have hαpi : α ≤ Real.pi := hαφ.trans hφpi
        have hsin : 0 ≤ Real.sin α := Real.sin_nonneg_of_mem_Icc ⟨hα0, hαpi⟩
        have himnonneg : 0 ≤ z.im := by rw [hzim]; exact mul_nonneg hρ hsin
        exact upper_circle_obstacle G hq0 hρlo hzρ himnonneg
  change -G.factor * R < z.re ∧ z.re < G.factor * R ∧
    |z.im| < G.slope * (G.factor * R - |z.re|) ∧
    G.obstacle * q - G.tilt * |z.re| < z.im
  exact ⟨houter.1, houter.2.1, houter.2.2, hαobs⟩

private lemma pi_lt_ten_thirds : Real.pi < (10 : ℝ) / 3 := by
  have hx : |(5 : ℝ) / 6| ≤ 1 := by norm_num
  have hcosPos : 0 < Real.cos ((5 : ℝ) / 6) := Real.cos_pos_of_le_one hx
  have hcosTaylor := Real.cos_bound hx
  have hcosUpper : Real.cos ((5 : ℝ) / 6) < 7 / 10 := by
    have hbound := (abs_sub_le_iff.mp hcosTaylor).1
    have hupper : Real.cos ((5 : ℝ) / 6) ≤
        (1 - ((5 : ℝ) / 6) ^ 2 / 2) + |(5 : ℝ) / 6| ^ 4 * (5 / 96) := by
      linarith
    have hrat :
        (1 - ((5 : ℝ) / 6) ^ 2 / 2) + |(5 : ℝ) / 6| ^ 4 * (5 / 96) < 7 / 10 := by
      norm_num
    exact lt_of_le_of_lt hupper hrat
  have hcosDouble : Real.cos ((5 : ℝ) / 3) =
      2 * Real.cos ((5 : ℝ) / 6) ^ 2 - 1 := by
    rw [show (5 : ℝ) / 3 = 2 * ((5 : ℝ) / 6) by ring, Real.cos_two_mul]
  have hcos : Real.cos ((5 : ℝ) / 3) < 0 := by
    rw [hcosDouble]
    have hsq : Real.cos ((5 : ℝ) / 6) ^ 2 ≤ (7 / 10 : ℝ) ^ 2 := by
      have hprod := mul_le_mul_of_nonneg_left hcosUpper.le hcosPos.le
      have hprod' := mul_le_mul_of_nonneg_left hcosUpper.le (by norm_num : 0 ≤ (7 / 10 : ℝ))
      nlinarith [hprod, hprod']
    nlinarith
  have hangle : Real.pi / 2 < (5 : ℝ) / 3 := by
    by_contra h
    have hcosNonneg : 0 ≤ Real.cos ((5 : ℝ) / 3) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], le_of_not_gt h⟩
    exact (not_lt_of_ge hcosNonneg) hcos
  nlinarith

private lemma upper_polygon_arc_facts (G : AdditiveLateralGeometry) {q R : ℝ}
    (hq : 1 < q) (hR : 4 * q < R) {w : ℂ}
    (hw : w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R true)
    (hρlo : 2 * q ≤ ‖w‖) (hρhi : ‖w‖ ≤ 2 * R) :
    ∃ φ : ℝ, |φ| ≤ 4 ∧ w = circleArcPoint ‖w‖ φ ∧
      ∀ θ ∈ Icc (0 : ℝ) 1,
        circleArcPoint ‖w‖ (θ * φ) ∈
          additivePolygon G.factor G.slope G.obstacle G.tilt q R true := by
  have hq0 : 0 < q := by linarith [G.threshold_large]
  have hOq : 0 < G.obstacle * q := mul_pos G.obstacle_positive hq0
  have hρ : 0 < ‖w‖ := by nlinarith [hρlo, hq0]
  have hw' : -G.factor * R < w.re ∧ w.re < G.factor * R ∧
      |w.im| < G.slope * (G.factor * R - |w.re|) ∧
      G.obstacle * q - G.tilt * |w.re| < w.im := by
    simpa [additivePolygon] using hw
  by_cases him : w.im < 0
  · by_cases hre : w.re < 0
    · let φ : ℝ := w.arg + 2 * Real.pi
      let u : ℝ := (-w).im / ‖w‖
      have hnumpos : 0 < (-w).im := by simpa using neg_pos.mpr him
      have hnumlt : (-w).im < G.tilt * |w.re| := by
        have h := hw'.2.2.2
        have himneg : (-w).im = -w.im := by simp
        rw [himneg]
        linarith
      have hnumltEight : (-w).im < (1 / 8) * ‖w‖ := by
        calc
          (-w).im = -w.im := by simp
          _ < G.tilt * |w.re| := hnumlt
          _ < (1 / 8) * |w.re| :=
            mul_lt_mul_of_pos_right G.tilt_small (abs_pos.mpr (ne_of_lt hre))
          _ ≤ (1 / 8) * ‖w‖ :=
            mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm w) (by norm_num)
      have huPos : 0 < u := div_pos hnumpos hρ
      have huLt : u < 1 / 8 := (div_lt_iff₀ hρ).2 hnumltEight
      have hpiSix : Real.pi / 6 ∈ Ioc (-(Real.pi / 2)) (Real.pi / 2) := by
        constructor <;> linarith [Real.pi_pos]
      have hsinBound : u < Real.sin (Real.pi / 6) := by
        rw [Real.sin_pi_div_six]
        exact huLt.trans (by norm_num)
      have harsin : Real.arcsin u < Real.pi / 6 :=
        (Real.arcsin_lt_iff_lt_sin' hpiSix).2 hsinBound
      have hpiSmall : Real.pi < 10 / 3 := pi_lt_ten_thirds
      have harg : w.arg = Real.arcsin u - Real.pi := by
        simpa [u] using Complex.arg_of_re_neg_of_im_neg hre him
      have hφeq : φ = Real.arcsin u + Real.pi := by
        dsimp [φ]
        rw [harg]
        ring
      have hφ0 : 0 ≤ φ := by
        rw [hφeq]
        have : 0 ≤ Real.arcsin u := Real.arcsin_nonneg.mpr huPos.le
        linarith [Real.pi_pos]
      have hφlt : φ < 7 * Real.pi / 6 := by
        rw [hφeq]
        linarith [harsin]
      have hφhi : φ ≤ 5 * Real.pi / 4 := by
        nlinarith [hφlt, Real.pi_pos]
      have hφlo : -(Real.pi / 2) ≤ φ := by linarith [Real.pi_pos]
      have hφabs : |φ| ≤ 4 := by
        rw [abs_of_nonneg hφ0]
        nlinarith [hφlt, hpiSmall]
      have hend : w = circleArcPoint ‖w‖ φ := by
        calc
          w = circleArcPoint ‖w‖ w.arg := by
            simpa [circleArcPoint] using (Complex.norm_mul_exp_arg_mul_I w).symm
          _ = circleArcPoint ‖w‖ φ := by
            dsimp [circleArcPoint, φ]
            rw [exp_arg_add_two_pi]
      exact ⟨φ, hφabs, hend,
        upper_circle_arc_mem G hq hR (norm_nonneg w) hρlo hρhi hw φ hφlo hφhi hend⟩
    · have hre0 : 0 ≤ w.re := le_of_not_gt hre
      let φ : ℝ := w.arg
      have hφneg : φ < 0 := by dsimp [φ]; exact Complex.arg_neg_iff.mpr him
      have hφlo : -(Real.pi / 2) ≤ φ := by
        dsimp [φ]
        exact Complex.neg_pi_div_two_le_arg_iff.mpr (Or.inl hre0)
      have hφhi : φ ≤ 5 * Real.pi / 4 := by linarith
      have hφabs : |φ| ≤ 4 := by
        rw [abs_of_nonpos hφneg.le]
        nlinarith [hφlo, Real.pi_le_four]
      have hend : w = circleArcPoint ‖w‖ φ := by
        simpa [circleArcPoint, φ] using (Complex.norm_mul_exp_arg_mul_I w).symm
      exact ⟨φ, hφabs, hend,
        upper_circle_arc_mem G hq hR (norm_nonneg w) hρlo hρhi hw φ hφlo hφhi hend⟩
  · have him0 : 0 ≤ w.im := le_of_not_gt him
    let φ : ℝ := w.arg
    have hφ0 : 0 ≤ φ := by dsimp [φ]; exact Complex.arg_nonneg_iff.mpr him0
    have hφpi : φ ≤ Real.pi := by dsimp [φ]; exact Complex.arg_le_pi w
    have hφlo : -(Real.pi / 2) ≤ φ := by linarith
    have hφhi : φ ≤ 5 * Real.pi / 4 := by linarith [Real.pi_pos]
    have hφabs : |φ| ≤ 4 := by
      rw [abs_of_nonneg hφ0]
      exact hφpi.trans Real.pi_le_four
    have hend : w = circleArcPoint ‖w‖ φ := by
      simpa [circleArcPoint, φ] using (Complex.norm_mul_exp_arg_mul_I w).symm
    exact ⟨φ, hφabs, hend,
      upper_circle_arc_mem G hq hR (norm_nonneg w) hρlo hρhi hw φ hφlo hφhi hend⟩

/- Proof sketch. (1) Upper polygon (`upper = true`): `Im w > o q - t |Re w|`; if
`|Re w| ≥ o q / 2` then `‖w‖ ≥ |Re w|`, otherwise `Im w > o q - t o q / 2 > o q / 2`
(`t < 1/8`), and `‖w‖ ≥ |Im w|`. The lower polygon is the mirror image (`-Im`).
(2) Upper polygon: every point has `Im w > -t |Re w| ≥ -|Re w| / 8`, so it has an argument
`φ ∈ (-π/2, 3π/2)`, `|φ| ≤ 4` (take `Complex.arg w` if `Im w ≥ 0` or `Re w > 0`, and
`Complex.arg w + 2π` if `Im w < 0` and `Re w < 0`); for the lower polygon use `-φ` of the
mirror point. Write `ρ = ‖w‖`, `ζ θ = ρ exp (i θ φ)`. The outer conditions hold on the whole
circle `|ζ| = ρ ≤ 2 R`: `|Re ζ| ≤ ρ < factor R` (`factor > 8`) and
`|Im ζ| ≤ ρ < slope (factor R - ρ)` (`slope > 2`, `factor R - ρ ≥ 6 R ≥ ρ`). For the obstacle
(upper case): if `θ φ ∈ [0, π]` then `Im ζ ≥ 0`, and either `|Re ζ| ≥ o q / t` (then
`o q - t |Re ζ| ≤ 0`, with equality excluded unless `Im ζ > 0`; note `|Re ζ| = ρ ≥ 2 q > o q / t`
when `Im ζ = 0`) or `|Re ζ| < o q / t ≤ q / 4`, so `Im ζ ≥ √(ρ² - q²/16) > o q`. If `φ < 0`
(then `Re w > 0`), along the arc `Re ζ ≥ Re w` and `Im ζ ≥ Im w`, so
`Im ζ ≥ Im w > o q - t Re w ≥ o q - t Re ζ`. If `φ > π`, symmetrically with `Re w < 0`. -/
/-- Points of a lateral polygon stay at distance at least `o q / 2` from the
origin, where `o` is the obstacle constant; and a point of modulus between `2 q`
and `2 R` is joined to the positive real axis by an arc of its circle, of angle
at most `4`, inside the polygon. -/
theorem polygon_arc_facts (G : AdditiveLateralGeometry) (upper : Bool) {q R : ℝ} (hq : 1 < q)
    (hR : 4 * q < R) :
    (∀ w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper,
      G.obstacle * q / 2 ≤ ‖w‖) ∧
    ∀ w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper,
      2 * q ≤ ‖w‖ → ‖w‖ ≤ 2 * R →
      ∃ φ : ℝ, |φ| ≤ 4 ∧ w = (‖w‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) ∧
        ∀ θ ∈ Icc (0 : ℝ) 1, (‖w‖ : ℂ) * Complex.exp (((θ * φ : ℝ) : ℂ) * Complex.I) ∈
          additivePolygon G.factor G.slope G.obstacle G.tilt q R upper := by
  constructor
  · intro w hw
    exact polygon_norm_lower_bound G upper hq hw
  · intro w hw hρlo hρhi
    cases upper with
    | true =>
      obtain ⟨φ, hφabs, hend, hpath⟩ :=
        upper_polygon_arc_facts G hq hR hw hρlo hρhi
      refine ⟨φ, hφabs, ?_, ?_⟩
      · simpa [circleArcPoint] using hend
      · intro θ hθ
        simpa [circleArcPoint] using hpath θ hθ
    | false =>
      let v : ℂ := (starRingEnd ℂ) w
      have hvMem : v ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R true := by
        exact (conjugate_polygon_iff G w).2 hw
      have hvNorm : ‖v‖ = ‖w‖ := by simp [v]
      have hvlo : 2 * q ≤ ‖v‖ := by rw [hvNorm]; exact hρlo
      have hvhi : ‖v‖ ≤ 2 * R := by rw [hvNorm]; exact hρhi
      obtain ⟨ψ, hψabs, hvend, hψpath⟩ :=
        upper_polygon_arc_facts G hq hR hvMem hvlo hvhi
      let φ : ℝ := -ψ
      have hφabs : |φ| ≤ 4 := by simpa [φ] using hψabs
      have hend : w = circleArcPoint ‖w‖ φ := by
        calc
          w = (starRingEnd ℂ) v := by simp [v]
          _ = (starRingEnd ℂ) (circleArcPoint ‖v‖ ψ) :=
            congrArg (starRingEnd ℂ) hvend
          _ = circleArcPoint ‖v‖ (-ψ) := circleArcPoint_conj ‖v‖ ψ
          _ = circleArcPoint ‖w‖ φ := by simp [φ, hvNorm]
      have hpath : ∀ θ ∈ Icc (0 : ℝ) 1,
          circleArcPoint ‖w‖ (θ * φ) ∈
            additivePolygon G.factor G.slope G.obstacle G.tilt q R false := by
        intro θ hθ
        have hconj : (starRingEnd ℂ) (circleArcPoint ‖w‖ (θ * φ)) =
            circleArcPoint ‖v‖ (θ * ψ) := by
          calc
            (starRingEnd ℂ) (circleArcPoint ‖w‖ (θ * φ)) =
                circleArcPoint ‖w‖ (-(θ * φ)) := circleArcPoint_conj ‖w‖ (θ * φ)
            _ = circleArcPoint ‖v‖ (θ * ψ) := by simp [φ, hvNorm]
        have hupper : (starRingEnd ℂ) (circleArcPoint ‖w‖ (θ * φ)) ∈
            additivePolygon G.factor G.slope G.obstacle G.tilt q R true := by
          rw [hconj]
          exact hψpath θ hθ
        exact (conjugate_polygon_iff G (circleArcPoint ‖w‖ (θ * φ))).mp hupper
      refine ⟨φ, hφabs, ?_, ?_⟩
      · simpa [circleArcPoint] using hend
      · intro θ hθ
        simpa [circleArcPoint] using hpath θ hθ

end Hilbert16.AdditiveA
