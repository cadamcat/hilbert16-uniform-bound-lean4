import Hilbert16.MixedLayers.GeometricGevreyDefs
import Hilbert16.MixedLayers.SmallActualDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:737–768`.

Write t=norm(h)>0 and use the supplied lower degree budget eps/t<=J+1. Since t<rho/4 and mass<=rho/(4t), each low-mass disk has radius>=2t. T.remainder bounds its error by2*v_i*2^(-(J+1)). Sum by comparison with D.summable and use J+1>=eps/t to bound the half power by exp(-eps*log2/t).
Constants: split at rho/(4*norm(h)); constant2*tsum majorant independent of f. -/
theorem gevrey_low_mass_bound {I : Type*} (D : GeometricGevreyData I) (T : NormalizedTaylorCalculus)
    (P : GeometricGevreyParameterFacts D) : ∀ eps : ℝ, 0 < eps → ∀ (f : I → ℂ → ℂ), GeometricGevreyFamily D f →
    ∀ h ∈ mixedSmallTransverse, ‖h‖ < geometricGevreySmallRadius D.radius → ∀ J : ℕ,
    eps / ‖h‖ ≤ ((J + 1 : ℕ) : ℝ) →
    ‖∑' i : I, if (D.mass i : ℝ) ≤ D.radius / (4 * ‖h‖) then
      f i h - gevreyTaylorPolynomial (f i) J h else 0‖ ≤
      2 * (∑' i : I, D.majorant i) *
        Real.exp (-(eps * Real.log 2) / ‖h‖) := by
  intro eps heps f hf h hh hsmall J hJ
  have hnorm : 0 < ‖h‖ := by
    by_contra hn
    have hz : h = 0 := norm_eq_zero.mp
      (le_antisymm (le_of_not_gt hn) (norm_nonneg h))
    subst h
    simpa [mixedSmallTransverse] using hh
  let t : ℝ := ‖h‖
  have ht : 0 < t := hnorm
  have htSmall : t < D.radius / 4 := by
    exact hsmall.trans_le P.small_le
  have hbudget : eps / t ≤ ((J + 1 : ℕ) : ℝ) := by
    simpa [t] using hJ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhalfPow : (1 / 2 : ℝ) ^ (J + 1) =
      Real.exp (((J + 1 : ℕ) : ℝ) * (-Real.log 2)) := by
    rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hhalfExp : Real.exp (((J + 1 : ℕ) : ℝ) * (-Real.log 2)) ≤
      Real.exp (-(eps * Real.log 2) / t) := by
    apply Real.exp_le_exp.mpr
    have hscaled := mul_le_mul_of_nonneg_right hbudget hlog2.le
    have horder : (eps * Real.log 2) / t ≤ ((J + 1 : ℕ) : ℝ) * Real.log 2 := by
      calc
        (eps * Real.log 2) / t = (eps / t) * Real.log 2 := by ring
        _ ≤ ((J + 1 : ℕ) : ℝ) * Real.log 2 := hscaled
    rw [mul_neg, neg_div]
    exact neg_le_neg horder
  have hpowExp : (1 / 2 : ℝ) ^ (J + 1) ≤
      Real.exp (-(eps * Real.log 2) / t) := hhalfPow.le.trans hhalfExp
  let C : ℝ := 2 * Real.exp (-(eps * Real.log 2) / t)
  have hpoint : ∀ i : I,
      ‖if (D.mass i : ℝ) ≤ D.radius / (4 * t) then
        f i h - gevreyTaylorPolynomial (f i) J h else 0‖ ≤ C * D.majorant i := by
    intro i
    by_cases hi : (D.mass i : ℝ) ≤ D.radius / (4 * t)
    · rw [if_pos hi]
      let R : ℝ := D.radius / (1 + (D.mass i : ℝ))
      have hR : 0 < R := by
        dsimp [R]
        exact div_pos D.radius_positive (by positivity)
      have hmassProd : (D.mass i : ℝ) * (4 * t) ≤ D.radius := by
        exact (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * t)).mp hi
      have hsmallProd : 2 * t ≤ D.radius / 2 := by
        nlinarith [htSmall]
      have hmassHalf : (D.mass i : ℝ) * (2 * t) ≤ D.radius / 2 := by
        nlinarith [hmassProd]
      have hradiusProd : (1 + (D.mass i : ℝ)) * (2 * t) ≤ D.radius := by
        nlinarith [hsmallProd, hmassHalf]
      have hradius : 2 * t ≤ R := by
        dsimp [R]
        apply (le_div_iff₀ (by positivity : (0 : ℝ) < 1 + (D.mass i : ℝ))).2
        nlinarith [hradiusProd]
      have hhalf : t ≤ R / 2 := by linarith
      have hratio : t / R ≤ (1 / 2 : ℝ) := by
        apply (div_le_iff₀ hR).2
        nlinarith [hhalf]
      have hratio0 : 0 ≤ t / R := by positivity
      have hpow : (t / R) ^ (J + 1) ≤ (1 / 2 : ℝ) ^ (J + 1) :=
        pow_le_pow_left₀ hratio0 hratio (J + 1)
      have hrem := T.remainder (f i) R (D.majorant i) hR
        (D.nonnegative i) (hf.analytic i) (hf.disk_bound i) J h
        (by simpa [t] using hhalf)
      calc
        ‖f i h - gevreyTaylorPolynomial (f i) J h‖ ≤
            2 * D.majorant i * (t / R) ^ (J + 1) := by
          simpa [t, R] using hrem
        _ ≤ 2 * D.majorant i * (1 / 2 : ℝ) ^ (J + 1) :=
          mul_le_mul_of_nonneg_left hpow (by positivity [D.nonnegative i])
        _ ≤ 2 * D.majorant i * Real.exp (-(eps * Real.log 2) / t) :=
          mul_le_mul_of_nonneg_left hpowExp (by positivity [D.nonnegative i])
        _ = C * D.majorant i := by dsimp [C]; ring
    · rw [if_neg hi]
      simp only [norm_zero]
      dsimp [C]
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.exp_nonneg _)) (D.nonnegative i)
  have hmajorant : Summable (fun i : I => C * D.majorant i) :=
    Summable.mul_left C D.summable
  have hnormSum : Summable (fun i : I => ‖if (D.mass i : ℝ) ≤ D.radius / (4 * t) then
      f i h - gevreyTaylorPolynomial (f i) J h else 0‖) :=
    hmajorant.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
  calc
    ‖∑' i : I, if (D.mass i : ℝ) ≤ D.radius / (4 * t) then
        f i h - gevreyTaylorPolynomial (f i) J h else 0‖ ≤
        ∑' i : I, ‖if (D.mass i : ℝ) ≤ D.radius / (4 * t) then
          f i h - gevreyTaylorPolynomial (f i) J h else 0‖ :=
      norm_tsum_le_tsum_norm hnormSum
    _ ≤ ∑' i : I, C * D.majorant i := hnormSum.tsum_le_tsum hpoint hmajorant
    _ = 2 * (∑' i : I, D.majorant i) * Real.exp (-(eps * Real.log 2) / t) := by
      rw [tsum_mul_left]
      dsimp [C]
      ring

end Hilbert16.MixedLayers
