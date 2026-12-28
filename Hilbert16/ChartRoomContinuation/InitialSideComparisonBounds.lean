import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialShiftedSideComparison
import Hilbert16.PackageProofs.RetainedContours.Construction.Band
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # Quantitative comparison of nearby side contours -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

/-- While the own cosine exceeds the first side level, the barrier
retains a fixed fraction of the owning real scale. Source: `02-flags.tex:602–630`. -/
theorem initialBarrier_re_ge_of_cos_ge
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} {C : ℝ} {power : ℕ} {w εmin u : ℝ}
    (regime : Regime H C power w εmin u) (constant : H.constant ≤ C)
    (polylog : H.polylogPower ≤ power) (angularWidth : 4 ≤ width) (weight : 2 ≤ w)
    {ε : ℝ} (angleLower : εmin ≤ ε) (angleUpper : 4 * ε * εmin ≤ 1) (anglePositive : 0 < εmin)
    (sign : Bool) (j : Fin m) {K t : ℝ} (powerLower : 2 ≤ K)
    (height : |t| ≤ 2 / P.rate j u)
    (cosine : ε / (2 * P.rate j u) ≤ Real.cos (th (D sign j) sign j u t)) :
    Real.exp (P.referenceLog j u) * Real.cos (th (D sign j) sign j u t) / 2 ≤
      ((D sign j).barrier j w K (atHeight sign u t)).re := by
  let X := Real.exp (P.referenceLog j u) * Real.cos (th (D sign j) sign j u t)
  have cosineNonnegative : 0 ≤ Real.cos (th (D sign j) sign j u t) :=
    (div_pos (anglePositive.trans_le angleLower) (by linarith only [regime.rate_pos' j])).le.trans cosine
  have Xnonneg : 0 ≤ X := mul_nonneg (Real.exp_pos _).le cosineNonnegative
  have own : X * (49 / 50) ≤ ((D sign j).scale j (atHeight sign u t)).re := by
    rw [scale_re_eq]
    have expLower : Real.exp (P.referenceLog j u) * (49 / 50) ≤
        Real.exp (rl (D sign j) sign j u t) := calc
      _ ≤ Real.exp (P.referenceLog j u) * Real.exp (-H.error.value u) :=
        mul_le_mul_of_nonneg_left (exp_neg_err_ge regime) (Real.exp_pos _).le
      _ = Real.exp (P.referenceLog j u - H.error.value u) := by
        rw [Real.exp_sub, Real.exp_neg, div_eq_mul_inv]
      _ ≤ _ := Real.exp_le_exp.mpr (rl_bounds regime angularWidth sign le_rfl height).1
    exact (by
      calc
        X * (49 / 50) = (Real.exp (P.referenceLog j u) * (49 / 50)) *
            Real.cos (th (D sign j) sign j u t) := by dsimp only [X]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right expLower cosineNonnegative)
  have later : w * ∑ i ∈ Finset.univ.filter (j < ·), ((D sign j).scale i (atHeight sign u t)).re ≤ X / 50 := by
    let indices := Finset.univ.filter (j < ·)
    have mPositive : (0 : ℝ) < m := by exact_mod_cast Fin.pos j
    rw [Finset.mul_sum]
    change (∑ i ∈ indices, w * ((D sign j).scale i (atHeight sign u t)).re) ≤ X / 50
    calc
      _ ≤ ∑ _i ∈ indices, X / (50 * (m : ℝ)) := Finset.sum_le_sum fun i hi =>
        later_term_small regime constant polylog angularWidth weight
          angleLower angleUpper anglePositive sign (Finset.mem_filter.mp hi).2 height cosine
      _ = (indices.card : ℝ) * (X / (50 * (m : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * (X / (50 * (m : ℝ))) := by
        have count := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (j < ·)
        rw [Finset.card_univ, Fintype.card_fin] at count
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)
      _ = _ := by field_simp
  have marginBound := margin_re_small regime constant polylog angularWidth weight
    angleLower anglePositive sign j powerLower height cosine
  change X / 2 ≤ _
  change (margin (D sign j) j K (atHeight sign u t)).re ≤ X / 50 at marginBound
  rw [barrier_re]
  unfold margin at marginBound
  linarith only [Xnonneg, own, later, marginBound]

/-- A cosine loss absorbed by half the real part at the original side
leaves a fixed multiplicative comparison of the two real scales.
Source: `02-flags.tex:602–634`. -/
theorem initialSide_scale_comparison_of_cosine_loss
    {oldLog newLog oldAngle newAngle loss bound : ℝ}
    (newCosine : 0 ≤ Real.cos newAngle) (relative : Real.exp (oldLog - newLog) ≤ bound)
    (cosineLoss : Real.cos oldAngle ≤ Real.cos newAngle + loss)
    (absorbed : Real.exp oldLog * loss ≤ (Real.exp oldLog * Real.cos oldAngle) / 2) :
    Real.exp oldLog * Real.cos oldAngle ≤ 2 * bound * (Real.exp newLog * Real.cos newAngle) := by
  have angle := mul_le_mul_of_nonneg_left cosineLoss (Real.exp_pos oldLog).le
  have exponent : Real.exp oldLog ≤ bound * Real.exp newLog := calc
    _ = Real.exp (oldLog - newLog) * Real.exp newLog := by rw [← Real.exp_add, sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_right relative (Real.exp_pos newLog).le
  have compare := mul_le_mul_of_nonneg_right exponent newCosine
  rw [mul_add] at angle
  rw [show 2 * bound * (Real.exp newLog * Real.cos newAngle) =
    2 * (bound * Real.exp newLog * Real.cos newAngle) by ring]
  linarith only [angle, absorbed, compare]

#print axioms initialBarrier_re_ge_of_cos_ge
#print axioms initialSide_scale_comparison_of_cosine_loss

end Hilbert16.FramePolynomial.ChartRoomAssembly
