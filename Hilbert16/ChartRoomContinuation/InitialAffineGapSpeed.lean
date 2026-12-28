import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagPaths.AffineSum
import Hilbert16.FlagPaths.RealCalc
/-! # The relative speed of an affine logarithmic gap -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Filter Hilbert16.Blueprint Hilbert16.FlagPaths
open scoped Topology

/-- When a gap has a positive leading exponential and the affine remainder
is small on both the value and rate scales, its relative speed is at most
twice the leading-node rate. Source `02-flags.tex:366–385,409–424`. -/
theorem initialPath_affine_relative_gap
    {m k : ℕ} {F : FlagSignature m k} (P : FreePath F) (i j lead : Fin m)
    {c : Fin m → ℝ} {β : ℝ → ℝ} (smooth : Smooth β) {u : ℝ}
    (gap : (fun v => P.referenceLog i v - P.referenceLog j v) =ᶠ[𝓝 u]
      affSum c P.referenceLog β)
    (control : AffineHyp c P.referenceLog β lead u) :
    (P.rate i u - P.rate j u) / (P.referenceLog i u - P.referenceLog j u) ≤ 2 * P.rate lead u := by
  have smoothLog (l : Fin m) : Smooth (P.referenceLog l) := fun r =>
    (P.referenceLog_smooth l).of_le (by exact_mod_cast le_top)
  have rateIdentity : P.rate i u - P.rate j u = deriv (affSum c P.referenceLog β) u := by
    have fi := ((smoothLog i) 1).differentiable (by norm_num) u
    have fj := ((smoothLog j) 1).differentiable (by norm_num) u
    exact (deriv_sub fi fj).symm.trans gap.deriv_eq
  have lower := (affSum_bounds control).1
  have leadPositive := control.lead_pos
  have gapPositive : 0 < affSum c P.referenceLog β u := (by positivity :
    0 < 3 / 4 * c lead * Real.exp (P.referenceLog lead u)).trans_le lower
  have rateNonnegative : 0 ≤ P.rate lead u := control.rate_nonneg lead le_rfl
  have scaledNonnegative : 0 ≤ c lead * (Real.exp (P.referenceLog lead u) * P.rate lead u) :=
    mul_nonneg leadPositive.le (mul_nonneg (Real.exp_pos _).le rateNonnegative)
  have upper : deriv (affSum c P.referenceLog β) u ≤
      5 / 4 * c lead * (Real.exp (P.referenceLog lead u) * P.rate lead u) := by
    rw [(hasDerivAt_affSum smoothLog smooth u).deriv, sum_split control]
    have later := later_sum_le control control.rate_nonneg control.rate_le
    have rem := control.rem_deriv
    have laterUpper := le_abs_self
      (∑ l ∈ Finset.univ.filter (lead < ·),
        c l * (Real.exp (P.referenceLog l u) * deriv (P.referenceLog l) u))
    unfold FreePath.rate
    nlinarith only [laterUpper, le_abs_self (deriv β u), later, rem]
  rw [gap.eq_of_nhds, rateIdentity, div_le_iff₀ gapPositive]
  calc
    _ ≤ 5 / 4 * c lead * (Real.exp (P.referenceLog lead u) * P.rate lead u) := upper
    _ ≤ (2 * P.rate lead u) * (3 / 4 * c lead * Real.exp (P.referenceLog lead u)) := by
      nlinarith only [scaledNonnegative]
    _ ≤ _ := mul_le_mul_of_nonneg_left lower (by positivity : 0 ≤ 2 * P.rate lead u)

#print axioms initialPath_affine_relative_gap

end Hilbert16.FramePolynomial.ChartRoomAssembly
