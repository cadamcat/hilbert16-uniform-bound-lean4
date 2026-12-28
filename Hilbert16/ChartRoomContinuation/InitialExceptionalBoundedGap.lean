import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialAffineGrowth
import Hilbert16.FlagPaths.AffineSum
import Hilbert16.FlagPaths.RealCap
/-! # Logarithmic gap bounds when the left node is scale bounded -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.FlagPaths

/-- A gap bounded by a fixed multiple of the right-hand scale incurs a
linear loss in the right-hand reference logarithm.
Source: `02-flags.tex:809–814`. -/
theorem initialLogGap_le_of_scale_bound {A f g : ℝ} (nonnegative : 0 ≤ A) (one : 1 ≤ f)
    (gapPositive : 0 ≤ g) (bound : g ≤ A * Real.exp f) :
    Real.log (1 + g) ≤ (1 + Real.log (1 + A)) * f := by
  have expOne : 1 ≤ Real.exp f := Real.one_le_exp (zero_le_one.trans one)
  have size : 1 + g ≤ (1 + A) * Real.exp f := by
    linarith only [bound, expOne]
  have logarithm := Real.log_le_log (show 0 < 1 + g by positivity) size
  have logNonnegative := Real.log_nonneg (show 1 ≤ 1 + A by linarith only [nonnegative])
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at logarithm
  have paid := le_mul_of_one_le_right logNonnegative one
  linarith only [logarithm, paid]

/-- At a dependent predecessor the triangular equation bounds the gap by
the scale at the immediate successor. Source: `02-flags.tex:338–364,809–812`. -/
theorem initialDependent_logGap_le {m k : ℕ} {F : FlagSignature m k} (P : FreePath F)
    {i j : Fin m} (adjacent : j.val = i.val + 1) (dependent : i ∉ Set.range F.freeNode)
    {M u : ℝ} (backgroundCap : 0 ≤ M) (past : P.start < u) (one : 1 ≤ P.referenceLog j u)
    (gapPositive : 0 ≤ P.referenceLog i u - P.referenceLog j u)
    (ordered : ∀ l, j ≤ l → P.referenceLog l u ≤ P.referenceLog j u)
    (background : |P.referenceBackground u i| ≤ M) :
    Real.log (1 + (P.referenceLog i u - P.referenceLog j u)) ≤
      (1 + Real.log (1 + (coeffMass (F.coefficient i) + M))) * P.referenceLog j u := by
  let f := P.referenceLog j u
  let X := Real.exp f
  have XOne : 1 ≤ X := Real.one_le_exp (zero_le_one.trans one)
  have nonnegative := add_nonneg (coeffMass_nonneg (F.coefficient i)) backgroundCap
  apply initialLogGap_le_of_scale_bound nonnegative one gapPositive
  have term (l : Fin m) : F.coefficient i l * Real.exp (P.referenceLog l u) ≤
      |F.coefficient i l| * X := by
    by_cases earlier : l ≤ i
    · simp [F.triangular i l earlier]
    · have later : j ≤ l := Fin.le_def.mpr (by rw [adjacent]; exact Nat.succ_le_of_lt (Fin.lt_def.mp (lt_of_not_ge earlier)))
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (ordered l later)) (abs_nonneg _))
  have sum := Finset.sum_le_sum (fun l (_ : l ∈ Finset.univ) => term l)
  rw [← Finset.sum_mul] at sum
  change _ ≤ coeffMass (F.coefficient i) * X at sum
  have backgroundBound : P.referenceBackground u i ≤ M * X :=
    ((le_abs_self _).trans background).trans (le_mul_of_one_le_right backgroundCap XOne)
  have value := P.dependent_agreement i u past dependent
  have fOne : 1 ≤ f := one
  change P.referenceLog i u - f ≤ (coeffMass (F.coefficient i) + M) * X
  linarith only [value, sum, backgroundBound, fOne]

/-- A bounded tuning controls the exceptional logarithmic gap whenever the
cap child is at most the right-hand reference. Source: `02-flags.tex:305–322,812–814`. -/
theorem initialCapped_logGap_le {x₀ a τ M u fRight : ℝ} {f : ℝ → ℝ}
    (inputPositive : 0 < x₀) (tuningPositive : 0 < τ) (tuningBound : τ ≤ M)
    (after : f u ≤ fRight) (one : 1 ≤ fRight) :
    Real.log (1 + capFun x₀ a τ f u) ≤ (1 + Real.log (1 + M)) * fRight := by
  apply initialLogGap_le_of_scale_bound (tuningPositive.le.trans tuningBound) one
    (capFun_pos inputPositive tuningPositive u).le
  exact (capFun_le_right inputPositive tuningPositive u).trans
    (mul_le_mul tuningBound (Real.exp_le_exp.mpr after) (Real.exp_pos _).le
      (tuningPositive.le.trans tuningBound))

#print axioms initialLogGap_le_of_scale_bound
#print axioms initialDependent_logGap_le
#print axioms initialCapped_logGap_le

end Hilbert16.FramePolynomial.ChartRoomAssembly
