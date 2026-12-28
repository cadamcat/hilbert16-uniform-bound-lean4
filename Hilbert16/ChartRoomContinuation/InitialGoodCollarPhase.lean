import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.Trig
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InnerBarrierAngle
/-! # Phase and height on the inward half of a good collar -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.Separation
open Hilbert16.PackageProofs.RetainedContours (pi_div_two_sub_arccos)

/-- The inward half of a good collar stays a fixed reciprocal-rate distance
above the real ray, and its own phase is within twice the reciprocal rate
of the vertical direction. Source `02-flags.tex:581–619,735–760`. -/
theorem initialGoodCollar_height_phase
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F} (G : AngularGeometry P)
    (sign : Bool) (j : Fin m) {u v : ℝ} (late : (G.room sign j).start < u)
    (error : G.error.value u ≤ 1 / 100) (rate : 4 ≤ P.rate j u)
    (half : G.epsilon j ≤ 1 / 2)
    (lower : (G.room sign j).good u - (G.room sign j).collarWidth u ≤ v)
    (upper : v ≤ (G.room sign j).good u) :
    3 / (4 * P.rate j u) < v ∧
      Real.pi / 2 - signedPhase G sign j j u v ≤ 2 / P.rate j u := by
  let B := G.room sign j
  let L := P.rate j u
  let g := B.good u
  let c := B.collarWidth u
  let θ := signedPhase G sign j j u
  change 4 ≤ L at rate
  change g - c ≤ v at lower
  change v ≤ g at upper
  have pos : 0 < L := by linarith
  obtain ⟨goodPos, small⟩ := B.collar_small u late
  change 0 < g at goodPos
  change c < g / 4 at small
  have vLarge : 3 / 4 * g < v := by linarith only [lower, small]
  have goodInside : atHeight sign u g ∈ B.domain := good_height_mem_band B late
  have goodPhase : 0 < θ g ∧ θ g < Real.pi / 2 := G.good_phase sign j u late
  have goodCos : Real.cos (θ g) = G.epsilon j / L := by
    have given := G.good_equation sign j u late
    cases sign <;> simpa [θ, signedPhase, lateralSign, Real.cos_neg, g, B, L] using given
  have halfDiv : G.epsilon j / L ≤ 1 := by
    rw [div_le_iff₀ pos, one_mul]
    linarith only [half, rate]
  have goodDeficit : Real.pi / 2 - θ g ≤ 1 / L := by
    have trig := (pi_div_two_sub_arccos (div_nonneg (G.epsilon_positive j).le pos.le) halfDiv).2
    rw [← goodCos, Real.arccos_cos goodPhase.1.le (by linarith [goodPhase.2, Real.pi_pos])] at trig
    rw [goodCos] at trig
    calc
      _ ≤ Real.pi / 2 * (G.epsilon j / L) := trig
      _ ≤ 2 * (G.epsilon j / L) := mul_le_mul_of_nonneg_right
        (by linarith [Real.pi_lt_four]) (div_nonneg (G.epsilon_positive j).le pos.le)
      _ ≤ 1 / L := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith only [half]) pos.le
  have phaseUpper : θ g ≤ (101 / 100) * (g * L) := by
    have bound := signedPhase_le_height_rate G goodInside (le_refl j) goodPos.le
    have pay := mul_le_mul_of_nonneg_right error (mul_nonneg goodPos.le pos.le)
    nlinarith only [bound, pay]
  have invRate : 1 / L ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) rate
  have gRate : 1 ≤ g * L := by linarith only [goodDeficit, phaseUpper, invRate, Real.pi_gt_d2]
  have height : 3 / (4 * L) < v := by
    rw [div_lt_iff₀ (mul_pos (by norm_num) pos)]
    have high := mul_lt_mul_of_pos_right vLarge pos
    nlinarith only [high, gRate]
  have span : θ g - θ v ≤ (101 / 100) * L * (g - v) := by
    have vInside : B.lower u < v := ((B.ordered u late).1.trans_le lower)
    have gInside : g < B.upper u := ((atHeight_mem_band_iff B u g).mp goodInside).2.2
    have bound := signedPhase_increment_le G late (le_refl j) vInside upper gInside
    have pay := mul_le_mul_of_nonneg_right error (mul_nonneg pos.le (sub_nonneg.mpr upper))
    nlinarith only [bound, pay]
  have collar := G.collar_width_quarter sign j u late
  change c ≤ G.epsilon j / (4 * L ^ 2) at collar
  have spanBound : θ g - θ v ≤ 1 / L := by
    calc
      _ ≤ (101 / 100) * L * (g - v) := span
      _ ≤ (101 / 100) * L * (G.epsilon j / (4 * L ^ 2)) :=
        mul_le_mul_of_nonneg_left (le_trans (by linarith only [lower]) collar) (by positivity)
      _ = ((101 / 400) * G.epsilon j) / L := by field_simp; ring
      _ ≤ 1 / L := div_le_div_of_nonneg_right (by linarith only [half]) pos.le
  refine ⟨height, ?_⟩
  change Real.pi / 2 - θ v ≤ 2 / L
  calc
    _ = (Real.pi / 2 - θ g) + (θ g - θ v) := by ring
    _ ≤ 1 / L + 1 / L := add_le_add goodDeficit spanBound
    _ = 2 / L := by rw [← add_div]; norm_num

#print axioms initialGoodCollar_height_phase

end Hilbert16.FramePolynomial.ChartRoomAssembly
