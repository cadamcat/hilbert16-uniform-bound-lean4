import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.FlagGeometry
/-
Reference-log growth on an angular geometry.

The rate lower bound `f' ≥ f / constant` multiplies the reference
logarithm by an exponential of elapsed time. A gap of
`constant * log 4` therefore gives the factor-four reduction used
to place a safe left column. The last free clock is exactly `exp`,
so the same factor four follows from a gap of `log 4`, and any
clock at least that fast does the same once its value at the left
endpoint is at most one third of the exponential increment.
A relative bound `f' ≥ f / 2` on the open interval gives the same
factor across a gap of `2 * log 4`, with no geometry constant.
Source: 03-separation.tex:807–817,888–898.
-/
namespace Hilbert16.RootTargets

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

end Hilbert16.RootTargets
