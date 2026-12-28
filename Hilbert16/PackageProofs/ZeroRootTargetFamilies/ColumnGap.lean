import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.FlagGeometry
/-!
# The original fixed-backstep reference gap

Source: 03-separation.tex:807–817,888–898,1378–1395.
-/

noncomputable section

namespace Hilbert16.PackageProofs.ZeroRootTargetFamilies

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- `f' ≥ c f` multiplies the reference logarithm across an interval. -/
theorem referenceLog_mul_growth (G : AngularGeometry P) (j : Fin m) {c a b : ℝ}
    (hc : ∀ u, G.commonStart < u → c * P.referenceLog j u ≤ P.rate j u)
    (ha : G.commonStart < a) (hab : a ≤ b) :
    P.referenceLog j a * Real.exp (c * (b - a)) ≤ P.referenceLog j b := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · let e : ℝ → ℝ := fun t => Real.exp (-c * t)
    let h : ℝ → ℝ := e * P.referenceLog j
    have hderiv : ∀ u, G.commonStart < u →
        HasDerivAt h ((-c * e u) * P.referenceLog j u + e u * P.rate j u) u := by
      intro u _hu
      have hf : HasDerivAt (P.referenceLog j) (P.rate j u) u := by
        simpa [FreePath.rate] using
          ((P.referenceLog_smooth j).differentiable (by decide)).differentiableAt.hasDerivAt
      have hexp : HasDerivAt e (-c * e u) u := by
        have hlin : HasDerivAt (fun t => -c * t) (-c) u := by
          simpa using (hasDerivAt_id u).const_mul (-c)
        simpa [e, mul_comm] using hlin.exp
      exact hexp.mul hf
    have hcont : ContinuousOn h (Icc a b) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        ((P.referenceLog_smooth j).continuous.continuousOn)
    have hdiff : DifferentiableOn ℝ h (Ioo a b) := by
      intro u hu
      exact (hderiv u (lt_trans ha hu.1)).differentiableAt.differentiableWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope h hlt hcont hdiff
    have hξstart : G.commonStart < ξ := lt_trans ha hξ.1
    have hnonneg : 0 ≤ deriv h ξ := by
      rw [(hderiv ξ hξstart).deriv]
      have hre :
          (-c * e ξ) * P.referenceLog j ξ + e ξ * P.rate j ξ =
          e ξ * (P.rate j ξ - c * P.referenceLog j ξ) := by ring
      rw [hre]
      exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hc ξ hξstart))
    have hgap : 0 < b - a := sub_pos.mpr hlt
    have hmono : h a ≤ h b := by
      have hdiff_nonneg : 0 ≤ (h b - h a) / (b - a) := by simpa [hslope] using hnonneg
      have hmul := mul_nonneg hdiff_nonneg (le_of_lt hgap)
      have hclear : (h b - h a) / (b - a) * (b - a) = h b - h a := by
        field_simp [ne_of_gt hgap]
      have : 0 ≤ h b - h a := by simpa [hclear] using hmul
      linarith
    have hexp_pos : 0 < Real.exp (c * b) := Real.exp_pos _
    have hrewrite : P.referenceLog j a * Real.exp (c * (b - a)) =
        h a * Real.exp (c * b) := by
      have hsum : -c * a + c * b = c * (b - a) := by ring
      dsimp only [h, e]
      calc
        P.referenceLog j a * Real.exp (c * (b - a))
            = P.referenceLog j a * Real.exp (-c * a + c * b) := by rw [← hsum]
        _ = P.referenceLog j a * (Real.exp (-c * a) * Real.exp (c * b)) := by
              rw [Real.exp_add]
        _ = Real.exp (-c * a) * P.referenceLog j a * Real.exp (c * b) := by ring
    have hright : h b * Real.exp (c * b) = P.referenceLog j b := by
      have hsum : -c * b + c * b = 0 := by ring
      dsimp only [h, e]
      calc
        Real.exp (-c * b) * P.referenceLog j b * Real.exp (c * b)
            = P.referenceLog j b * (Real.exp (-c * b) * Real.exp (c * b)) := by ring
        _ = P.referenceLog j b * Real.exp (-c * b + c * b) := by rw [← Real.exp_add]
        _ = P.referenceLog j b * Real.exp 0 := by rw [hsum]
        _ = P.referenceLog j b := by rw [Real.exp_zero, mul_one]
    calc
      P.referenceLog j a * Real.exp (c * (b - a))
          = h a * Real.exp (c * b) := hrewrite
      _ ≤ h b * Real.exp (c * b) := mul_le_mul_of_nonneg_right hmono hexp_pos.le
      _ = P.referenceLog j b := hright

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


end Hilbert16.PackageProofs.ZeroRootTargetFamilies
