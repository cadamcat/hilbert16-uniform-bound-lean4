import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.RootTargets.RootGrowth
/-
A safe-interval column inherits the factor-four reference reduction.

If the backstep dominates `constant * log 4` plus the search length, every
real in that interval sits at least `constant * log 4` to the left of the
anchor. The reference logarithm therefore grows by a factor four.
Source: 03-separation.tex:807–817,888–898.
-/
namespace Hilbert16.RootTargets

open Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Every column in a long enough safe interval has the factor-four gap. -/
theorem safe_interval_factor_four (G : AngularGeometry P) (p : Fin m)
    {anchor backstep length column : ℝ}
    (hstart : G.commonStart < anchor - backstep)
    (hgap : G.constant * Real.log 4 + length ≤ backstep)
    (hlo : anchor - backstep ≤ column)
    (hhi : column ≤ anchor - backstep + length) :
    4 * P.referenceLog p column ≤ P.referenceLog p anchor := by
  have hlog : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hnonneg : 0 ≤ G.constant * Real.log 4 :=
    mul_nonneg G.constant_positive.le hlog
  have hcol : G.commonStart < column := by linarith
  have hle : column ≤ anchor := by linarith
  have hdist : G.constant * Real.log 4 ≤ anchor - column := by linarith
  exact referenceLog_factor_four G p hcol hle hdist

/-- With a real rate bound `f ≤ K f'` after the common start, every column in
a safe interval at least `K * log 4` from the anchor has the factor-four gap.
The geometry constant is not used. -/
theorem safe_interval_factor_four_of_rate (G : AngularGeometry P) (p : Fin m)
    {K anchor backstep length column : ℝ} (hK : 0 < K)
    (hrate : ∀ u, G.commonStart < u → P.referenceLog p u ≤ K * P.rate p u)
    (hstart : G.commonStart < anchor - backstep)
    (hgap : K * Real.log 4 + length ≤ backstep)
    (hlo : anchor - backstep ≤ column)
    (hhi : column ≤ anchor - backstep + length) :
    4 * P.referenceLog p column ≤ P.referenceLog p anchor := by
  have hlog : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hnonneg : 0 ≤ K * Real.log 4 := mul_nonneg hK.le hlog
  have hcol : G.commonStart < column := by linarith
  have hle : column ≤ anchor := by linarith
  have hdist : K * Real.log 4 ≤ anchor - column := by linarith
  have hc : ∀ u, G.commonStart < u → (1 / K) * P.referenceLog p u ≤ P.rate p u := by
    intro u hu
    have h := hrate u hu
    rw [one_div, inv_mul_le_iff₀ hK]
    exact h
  have hmul := referenceLog_mul_growth G p hc hcol hle
  have hl4 : Real.log 4 ≤ (1 / K) * (anchor - column) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hK]
    linarith
  have hexp : (4 : ℝ) ≤ Real.exp ((1 / K) * (anchor - column)) := by
    calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp ((1 / K) * (anchor - column)) := Real.exp_le_exp.mpr hl4
  have hpos : 0 ≤ P.referenceLog p column := by
    have hroom : (G.room true p).start < column := by rwa [G.common_start]
    have := G.reference_positive true p p column hroom
    linarith
  calc 4 * P.referenceLog p column
      ≤ Real.exp ((1 / K) * (anchor - column)) * P.referenceLog p column :=
        mul_le_mul_of_nonneg_right hexp hpos
    _ = P.referenceLog p column * Real.exp ((1 / K) * (anchor - column)) := mul_comm _ _
    _ ≤ P.referenceLog p anchor := hmul

#print axioms safe_interval_factor_four
#print axioms safe_interval_factor_four_of_rate

end Hilbert16.RootTargets
