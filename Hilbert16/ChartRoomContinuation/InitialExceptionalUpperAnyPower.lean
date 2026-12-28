import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.Uniform
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.UniformBounds
/-! # The exceptional log-rate estimate for polynomial buffers -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis
  Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath

/-- A logarithmic gap estimate with coefficient one on the exceptional datum
gives the exceptional log-rate bound with the same coefficient. The error
modulus works for all points with the specified polynomial retained buffer.
Source `02-flags.tex:793–829` and `03-separation.tex:959–980`. -/
theorem initialExceptional_upper_of_power_exists (B C : ℝ) (cap : 0 ≤ B) (gapCap : 0 ≤ C) (p n : ℕ) :
    ∃ E : VanishingModulus, ∀ {prev next f gap ent u retained : ℝ},
      0 ≤ prev → 0 ≤ next → 1 ≤ f → 0 ≤ gap → Real.exp u ≤ f →
      prev - next ≤ B * next * gap → next ≤ B * f * (1 + Real.log f) ^ p →
      Real.log (1 + gap) ≤ ent + C * f → Real.exp f / (1 + f) ^ n ≤ retained →
      Real.log (2 + prev) ≤ ent + E.value u * retained := by
  let loss : ℝ := C + ((p : ℝ) + 1) + (Real.log (2 + B) + Real.log (1 + B))
  have logCap : 0 ≤ Real.log (2 + B) + Real.log (1 + B) :=
    add_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by linarith))
  have lossNonnegative : 0 ≤ loss := by dsimp [loss]; positivity
  obtain ⟨D, DOne, polynomial⟩ := exists_poly_exp_half (n + 1)
  let E := expModulus (loss * D) (mul_nonneg lossNonnegative (by linarith))
    Real.exp Real.tendsto_exp_atTop
  refine ⟨E, ?_⟩
  intro prev next f gap ent u retained prevNonnegative nextNonnegative fOne gapNonnegative expFloor
    relative rate logGap buffer
  have prevProduct : 2 + prev ≤ (2 + next) * (1 + B) * (1 + gap) := calc
    _ ≤ (2 + next) * (1 + B * gap) := by
      nlinarith only [relative, mul_nonneg cap gapNonnegative]
    _ ≤ (2 + next) * ((1 + B) * (1 + gap)) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [cap, gapNonnegative]) (by positivity)
    _ = _ := by ring
  have logPrev := Real.log_le_log (show 0 < 2 + prev by positivity) prevProduct
  rw [Real.log_mul (by positivity) (by linarith : 1 + gap ≠ 0),
    Real.log_mul (by positivity) (by linarith : 1 + B ≠ 0)] at logPrev
  have nextPoly : next ≤ B * (1 + f) ^ (p + 1) := by
    refine rate.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_plog_le fOne p) cap
  have polyOne : 1 ≤ (1 + f) ^ (p + 1) := one_le_pow₀ (by linarith)
  have nextProduct : 2 + next ≤ (2 + B) * (1 + f) ^ (p + 1) := by
    nlinarith only [nextPoly, polyOne]
  have logNext := Real.log_le_log (show 0 < 2 + next by positivity) nextProduct
  rw [Real.log_mul (by linarith : 2 + B ≠ 0) (by positivity), Real.log_pow] at logNext
  push_cast at logNext
  have logRef : Real.log (1 + f) ≤ f := by
    linarith only [Real.log_le_sub_one_of_pos (show 0 < 1 + f by linarith)]
  have weightedLog := mul_le_mul_of_nonneg_left logRef (by positivity : 0 ≤ (p : ℝ) + 1)
  have fixedLoss := le_mul_of_one_le_right logCap fOne
  have bound : Real.log (2 + prev) ≤ ent + loss * f := by
    dsimp only [loss]
    linarith only [logPrev, logNext, weightedLog, fixedLoss, logGap]
  have small := exc_err (p := n) lossNonnegative polynomial (by linarith) expFloor
  have paid : loss * f ≤ E.value u * retained := by
    calc
      _ ≤ E.value u * (Real.exp f / (1 + f) ^ n) := by
        simpa only [E, expModulus, mul_div_assoc] using small
      _ ≤ _ := mul_le_mul_of_nonneg_left buffer (E.nonnegative u)
  exact bound.trans (add_le_add (le_refl ent) paid)

#print axioms initialExceptional_upper_of_power_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
