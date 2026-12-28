import Hilbert16.MixedLayers.GeometricGevreyDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:737–768`.

Let a=-log eta>0. The supplied degree budget gives J*t<=cutoff<=a*rho/16. The inequality1+x<=exp x gives(1+(1+M)*t/rho)^J<=exp(a*(1+M)/16). Multiply by eta^M=exp(-a*M), enlarge to exp(a/8)*(sqrt eta)^M, and include the extra1 with factor2.
Constants: uniform in M and t>0; cutoff=min1(a*rho/16). -/
theorem gevrey_high_mass_growth (rho eta : ℝ) (hrho : 0 < rho) (heta : 0 < eta) (heta1 : eta < 1) :
    ∀ (M : ℕ) (t : ℝ), 0 < t → ∀ J : ℕ, (J : ℝ) * t ≤ geometricGevreyCutoff rho eta →
    eta ^ M * (1 + (1 + (1 + (M : ℝ)) * t / rho) ^ J) ≤
      2 * Real.exp ((-Real.log eta) / 8) * (Real.sqrt eta) ^ M := by
  intro M t ht J hJ
  let a : ℝ := -Real.log eta
  let b : ℝ := 1 + (M : ℝ)
  let x : ℝ := b * t / rho
  let base : ℝ := 1 + x
  have ha : 0 < a := by
    dsimp [a]
    exact neg_pos.mpr (Real.log_neg heta heta1)
  have hb : 0 < b := by
    dsimp [b]
    positivity
  have hx : 0 ≤ x := by
    dsimp [x]
    positivity
  have hcut : geometricGevreyCutoff rho eta ≤ a * rho / 16 := by
    dsimp [geometricGevreyCutoff, a]
    exact min_le_right _ _
  have hJx : (J : ℝ) * x ≤ a * b / 16 := by
    calc
      (J : ℝ) * x = ((J : ℝ) * t) * (b / rho) := by
        dsimp [x]
        ring
      _ ≤ (a * rho / 16) * (b / rho) :=
        mul_le_mul_of_nonneg_right (hJ.trans hcut) (by positivity)
      _ = a * b / 16 := by
        field_simp [ne_of_gt hrho]
  have hbase : base ≤ Real.exp x := by
    dsimp [base]
    have h := Real.add_one_le_exp x
    linarith
  have hpow : base ^ J ≤ Real.exp (a * b / 16) := by
    have hpow : base ^ J ≤ Real.exp ((J : ℝ) * x) := by
      calc
        base ^ J ≤ (Real.exp x) ^ J :=
          pow_le_pow_left₀ (by dsimp [base]; linarith) hbase J
        _ = Real.exp ((J : ℝ) * x) := by
          rw [← Real.exp_nat_mul x J]
    exact hpow.trans (Real.exp_le_exp.mpr hJx)
  have heta_exp : eta = Real.exp (-a) := by
    calc
      eta = Real.exp (Real.log eta) := (Real.exp_log heta).symm
      _ = Real.exp (-a) := by congr 1; dsimp [a]; ring
  have heta_pow : eta ^ M = Real.exp (-a * (M : ℝ)) := by
    rw [heta_exp, ← Real.exp_nat_mul (-a) M]
    congr 1
    ring
  have hsqrt_exp : Real.sqrt eta = Real.exp (-a / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos heta]
    rw [show Real.log eta = -a by dsimp [a]; ring]
    congr 1
    ring
  have hsqrt_pow : (Real.sqrt eta) ^ M = Real.exp (-a * (M : ℝ) / 2) := by
    rw [hsqrt_exp, ← Real.exp_nat_mul (-a / 2) M]
    congr 1
    ring
  have hm : 0 ≤ (M : ℝ) := by positivity
  have hbaseTail : Real.exp (-a * (M : ℝ)) ≤
      Real.exp (a / 8) * Real.exp (-a * (M : ℝ) / 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg ha.le hm]
  have hpowTail : Real.exp (-a * (M : ℝ)) * base ^ J ≤
      Real.exp (a / 8) * Real.exp (-a * (M : ℝ) / 2) := by
    calc
      Real.exp (-a * (M : ℝ)) * base ^ J ≤
          Real.exp (-a * (M : ℝ)) * Real.exp (a * b / 16) :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _)
      _ = Real.exp (-a * (M : ℝ) + a * b / 16) := by
        rw [← Real.exp_add]
      _ ≤ Real.exp (a / 8) * Real.exp (-a * (M : ℝ) / 2) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        dsimp [b]
        nlinarith [mul_nonneg ha.le hm]
  calc
    eta ^ M * (1 + (1 + (1 + (M : ℝ)) * t / rho) ^ J) =
        Real.exp (-a * (M : ℝ)) + Real.exp (-a * (M : ℝ)) * base ^ J := by
      rw [heta_pow]
      ring
    _ ≤ Real.exp (a / 8) * Real.exp (-a * (M : ℝ) / 2) +
        Real.exp (a / 8) * Real.exp (-a * (M : ℝ) / 2) :=
      add_le_add hbaseTail hpowTail
    _ = 2 * Real.exp ((-Real.log eta) / 8) * (Real.sqrt eta) ^ M := by
      rw [hsqrt_pow]
      dsimp [a]
      ring

end Hilbert16.MixedLayers
