import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonLogRates
/-! # Pointwise perturbation of triangular logarithms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint
open Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison

/-- At a common point, the triangular relations propagate a componentwise
background error with a factor bounded by the rate of the node. The same
constant works at every point satisfying the weighted child bound.
Source: `02-flags.tex:735–760`, `04-calculus.tex:795–812`. -/
theorem logarithm_sub_le_of_weighted_children
    {m k : ℕ} {F : FlagSignature m k} {P P' : FreePath F}
    (D : BandDetermination P) (D' : BandDetermination P') {z : ℂ}
    (oldDomain : z ∈ D.domain) (newDomain : z ∈ D'.domain)
    (freeLog : P'.freeLog z = P.freeLog z) (j : Fin m)
    (realPart : ∀ l, j ≤ l →
      (D'.logarithm l z).re ≤ P.referenceLog l z.re + 1 ∧
      (D.logarithm l z).re ≤ P.referenceLog l z.re + 1)
    (rateOne : ∀ l, j ≤ l → 1 ≤ P.rate l z.re)
    {K B : ℝ} (Knonneg : 0 ≤ K) (Bnonneg : 0 ≤ B)
    (weighted : ∀ i, j ≤ i → i ∉ range F.freeNode →
      ∑ l, |F.coefficient i l| * (Real.exp (P.referenceLog l z.re) * P.rate l z.re) ≤
        K * P.rate i z.re)
    (background : ∀ i, j ≤ i → i ∉ range F.freeNode →
      ‖D'.background z i - D.background z i‖ ≤ B)
    (i : Fin m) (ji : j ≤ i) :
    ‖D'.logarithm i z - D.logarithm i z‖ ≤ (1 + Real.exp 1 * K) ^ m * P.rate i z.re * B := by
  let C := 1 + Real.exp 1 * K
  have COne : 1 ≤ C := le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le Knonneg)
  have bound (step : ℕ) (i : Fin m) (ji : j ≤ i) (rank : m ≤ i.val + step) :
      ‖D'.logarithm i z - D.logarithm i z‖ ≤ C ^ step * P.rate i z.re * B := by
    induction step generalizing i with
    | zero => have := i.isLt; omega
    | succ step ih =>
      have rate := rateOne i ji
      by_cases free : i ∈ range F.freeNode
      · obtain ⟨index, rfl⟩ := free
        rw [D'.free_identity z newDomain, D.free_identity z oldDomain, freeLog, sub_self, norm_zero]
        positivity
      · let w : Fin m → ℝ := fun l =>
          |F.coefficient i l| * (Real.exp (P.referenceLog l z.re) * P.rate l z.re)
        let factor := Real.exp 1 * C ^ step * B
        have term (l : Fin m) :
            ‖(F.coefficient i l : ℂ) *
              (Complex.exp (D'.logarithm l z) - Complex.exp (D.logarithm l z))‖ ≤ factor * w l := by
          by_cases coefficientZero : F.coefficient i l = 0
          · simp [w, coefficientZero]
          · have later : i < l := lt_of_not_ge (fun h => coefficientZero (F.triangular i l h))
            have jl := ji.trans later.le
            have laterValue : i.val < l.val := later
            have previous := ih l jl (by omega)
            have expDiff := ulog_norm_exp_sub_exp_le (realPart l jl).1 (realPart l jl).2
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            calc
              _ ≤ |F.coefficient i l| *
                  (Real.exp (P.referenceLog l z.re + 1) * (C ^ step * P.rate l z.re * B)) :=
                mul_le_mul_of_nonneg_left
                  (expDiff.trans (mul_le_mul_of_nonneg_left previous (Real.exp_pos _).le)) (abs_nonneg _)
              _ = factor * w l := by rw [Real.exp_add]; dsimp [factor, w]; ring
        have sumBound :
            ‖∑ l, (F.coefficient i l : ℂ) *
              (Complex.exp (D'.logarithm l z) - Complex.exp (D.logarithm l z))‖ ≤
                factor * (K * P.rate i z.re) := by
          calc
            _ ≤ ∑ l, factor * w l :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => term l)
            _ = factor * ∑ l, w l := (Finset.mul_sum _ _ _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_left (weighted i ji free) (by dsimp [factor]; positivity)
        have difference : D'.logarithm i z - D.logarithm i z =
            (∑ l, (F.coefficient i l : ℂ) *
              (Complex.exp (D'.logarithm l z) - Complex.exp (D.logarithm l z))) +
              (D'.background z i - D.background z i) := by
          rw [D'.dependency_identity z newDomain i free, D.dependency_identity z oldDomain i free]
          simp only [mul_sub, Finset.sum_sub_distrib]
          ring
        have base : B ≤ C ^ step * P.rate i z.re * B := by
          have powerOne : 1 ≤ C ^ step := one_le_pow₀ COne
          simpa using
            mul_le_mul_of_nonneg_right (mul_le_mul powerOne rate zero_le_one (by positivity)) Bnonneg
        rw [difference]
        calc
          _ ≤ _ := (norm_add_le _ _).trans (add_le_add sumBound (background i ji free))
          _ ≤ factor * (K * P.rate i z.re) + C ^ step * P.rate i z.re * B :=
            add_le_add_right base _
          _ = C ^ (step + 1) * P.rate i z.re * B := by rw [pow_succ]; dsimp [factor, C]; ring
  exact bound m i ji (by omega)

#print axioms logarithm_sub_le_of_weighted_children

end Hilbert16.FramePolynomial.ChartRoomAssembly
