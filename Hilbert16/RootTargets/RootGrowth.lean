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

/-- A time gap of `constant * log 4` gives the factor-four reference reduction. -/
theorem referenceLog_factor_four (G : AngularGeometry P) (j : Fin m) {a b : ℝ}
    (ha : G.commonStart < a) (hab : a ≤ b)
    (hgap : G.constant * Real.log 4 ≤ b - a) :
    4 * P.referenceLog j a ≤ P.referenceLog j b := by
  have hC : 0 < G.constant := G.constant_positive
  have hrate : ∀ u, G.commonStart < u →
      (1 / G.constant) * P.referenceLog j u ≤ P.rate j u := by
    intro u hu
    have hstart : (G.room true j).start < u := by rwa [G.common_start]
    have hlow := (G.real_rate_bounds true j j u hstart).1
    calc
      (1 / G.constant) * P.referenceLog j u
          = P.referenceLog j u / G.constant := by
            rw [one_div, mul_comm, ← div_eq_mul_inv]
      _ ≤ P.rate j u := hlow
  have hmul := referenceLog_mul_growth G j hrate ha hab
  have hlog : Real.log 4 ≤ (1 / G.constant) * (b - a) := by
    have hdiv : Real.log 4 ≤ (b - a) / G.constant :=
      (le_div_iff₀ hC).mpr (by simpa [mul_comm] using hgap)
    calc
      Real.log 4 ≤ (b - a) / G.constant := hdiv
      _ = (1 / G.constant) * (b - a) := by rw [div_eq_mul_inv, mul_comm, ← one_div]
  have hexp : (4 : ℝ) ≤ Real.exp ((1 / G.constant) * (b - a)) := by
    have h4 : (0 : ℝ) < 4 := by norm_num
    calc
      (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log h4).symm
      _ ≤ Real.exp ((1 / G.constant) * (b - a)) := Real.exp_le_exp.mpr hlog
  have hpos : 0 ≤ P.referenceLog j a := by
    have hstart : (G.room true j).start < a := by rwa [G.common_start]
    have hone : 1 < P.referenceLog j a := G.reference_positive true j j a hstart
    linarith
  calc
    4 * P.referenceLog j a
        ≤ Real.exp ((1 / G.constant) * (b - a)) * P.referenceLog j a :=
          mul_le_mul_of_nonneg_right hexp hpos
    _ = P.referenceLog j a * Real.exp ((1 / G.constant) * (b - a)) := mul_comm _ _
    _ ≤ P.referenceLog j b := hmul

/-- A clock at least as fast as `exp` gains the exponential increment. -/
theorem referenceLog_exp_increment (P : FreePath F) (j : Fin m) {a b : ℝ}
    (hab : a ≤ b)
    (hrate : ∀ u, a < u → u < b → Real.exp u ≤ P.rate j u) :
    P.referenceLog j a + (Real.exp b - Real.exp a) ≤ P.referenceLog j b := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · let h : ℝ → ℝ := fun t => P.referenceLog j t - Real.exp t
    have hderiv : ∀ u, a < u → u < b →
        HasDerivAt h (P.rate j u - Real.exp u) u := by
      intro u _ _
      have hf : HasDerivAt (P.referenceLog j) (P.rate j u) u := by
        simpa [FreePath.rate] using
          ((P.referenceLog_smooth j).differentiable (by decide)).differentiableAt.hasDerivAt
      exact hf.sub (Real.hasDerivAt_exp u)
    have hcont : ContinuousOn h (Icc a b) :=
      ((P.referenceLog_smooth j).continuous.continuousOn).sub
        Real.continuous_exp.continuousOn
    have hdiff : DifferentiableOn ℝ h (Ioo a b) := by
      intro u hu
      exact (hderiv u hu.1 hu.2).differentiableAt.differentiableWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope h hlt hcont hdiff
    have hnonneg : 0 ≤ deriv h ξ := by
      rw [(hderiv ξ hξ.1 hξ.2).deriv]
      exact sub_nonneg.mpr (hrate ξ hξ.1 hξ.2)
    have hgap : 0 < b - a := sub_pos.mpr hlt
    have hmono : h a ≤ h b := by
      have hdiff_nonneg : 0 ≤ (h b - h a) / (b - a) := by simpa [hslope] using hnonneg
      have hmul := mul_nonneg hdiff_nonneg (le_of_lt hgap)
      have hclear : (h b - h a) / (b - a) * (b - a) = h b - h a := by
        field_simp [ne_of_gt hgap]
      linarith [show 0 ≤ h b - h a by simpa [hclear] using hmul]
    have : P.referenceLog j a - Real.exp a ≤ P.referenceLog j b - Real.exp b := hmono
    linarith

/-- Once the left value is at most one third of the exponential increment,
the reference logarithm grows by a factor four. -/
theorem referenceLog_factor_four_of_exp_rate (P : FreePath F) (j : Fin m) {a b : ℝ}
    (hab : a ≤ b)
    (hrate : ∀ u, a < u → u < b → Real.exp u ≤ P.rate j u)
    (hupper : P.referenceLog j a * 3 ≤ Real.exp b - Real.exp a) :
    4 * P.referenceLog j a ≤ P.referenceLog j b := by
  have hinc := referenceLog_exp_increment P j hab hrate
  linarith

/-- The last free clock equals `exp`, so a gap of `log 4` multiplies it by four. -/
theorem smallest_log_factor_four (P : FreePath F) {a b : ℝ}
    (ha : P.start < a) (hab : a ≤ b) (hgap : Real.log 4 ≤ b - a) :
    4 * P.referenceLog P.smallestNode a ≤ P.referenceLog P.smallestNode b := by
  have hrate : ∀ u, a < u → u < b → Real.exp u ≤ P.rate P.smallestNode u := by
    intro u hu _
    have hstart : P.start < u := lt_trans ha hu
    have hfun : P.referenceLog P.smallestNode =ᶠ[𝓝 u] Real.exp := by
      filter_upwards [Ioi_mem_nhds hstart] with v hv
      exact P.smallest_log v hv
    have hrateeq : P.rate P.smallestNode u = Real.exp u := by
      simpa only [FreePath.rate, Real.deriv_exp] using hfun.deriv_eq
    exact le_of_eq hrateeq.symm
  have hupper : P.referenceLog P.smallestNode a * 3 ≤ Real.exp b - Real.exp a := by
    rw [P.smallest_log a ha]
    have h4 : (0 : ℝ) < 4 := by norm_num
    have hexp : Real.exp (Real.log 4 + a) ≤ Real.exp b :=
      Real.exp_le_exp.mpr (by linarith)
    have hstep : Real.exp (Real.log 4 + a) - Real.exp a ≤ Real.exp b - Real.exp a :=
      sub_le_sub_right hexp _
    have hident : Real.exp a * 3 = Real.exp (Real.log 4 + a) - Real.exp a := by
      rw [Real.exp_add, Real.exp_log h4]
      ring
    linarith
  exact referenceLog_factor_four_of_exp_rate P P.smallestNode hab hrate hupper

/-- A safe interval at least `log 4` from its right end multiplies the last
free clock by four. The geometry constant is not required. -/
theorem smallest_interval_factor_four (P : FreePath F)
    {anchor backstep length column : ℝ}
    (hstart : P.start < anchor - backstep)
    (hgap : Real.log 4 + length ≤ backstep)
    (hlo : anchor - backstep ≤ column)
    (hhi : column ≤ anchor - backstep + length) :
    4 * P.referenceLog P.smallestNode column ≤
      P.referenceLog P.smallestNode anchor := by
  have hcol : P.start < column := by linarith
  have hle : column ≤ anchor := by
    have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  have hdist : Real.log 4 ≤ anchor - column := by linarith
  exact smallest_log_factor_four P hcol hle hdist

/-- `f' ≥ c f` on the open interval multiplies the reference logarithm.
The geometry constant is not used. -/
theorem referenceLog_relative_growth (P : FreePath F) (j : Fin m) {c a b : ℝ}
    (hab : a ≤ b)
    (hrate : ∀ u, a < u → u < b → c * P.referenceLog j u ≤ P.rate j u) :
    P.referenceLog j a * Real.exp (c * (b - a)) ≤ P.referenceLog j b := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · let e : ℝ → ℝ := fun t => Real.exp (-c * t)
    let h : ℝ → ℝ := e * P.referenceLog j
    have hderiv : ∀ u, a < u → u < b →
        HasDerivAt h ((-c * e u) * P.referenceLog j u + e u * P.rate j u) u := by
      intro u _ _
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
      exact (hderiv u hu.1 hu.2).differentiableAt.differentiableWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope h hlt hcont hdiff
    have hnonneg : 0 ≤ deriv h ξ := by
      rw [(hderiv ξ hξ.1 hξ.2).deriv]
      have hre :
          (-c * e ξ) * P.referenceLog j ξ + e ξ * P.rate j ξ =
          e ξ * (P.rate j ξ - c * P.referenceLog j ξ) := by ring
      rw [hre]
      exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hrate ξ hξ.1 hξ.2))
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

/-- A gap of `2 * log 4` multiplies a clock whose rate is at least half its value. -/
theorem referenceLog_factor_four_of_half_rate (P : FreePath F) (j : Fin m) {a b : ℝ}
    (hab : a ≤ b)
    (hrate : ∀ u, a < u → u < b → P.referenceLog j u / 2 ≤ P.rate j u)
    (hpos : 0 ≤ P.referenceLog j a)
    (hgap : 2 * Real.log 4 ≤ b - a) :
    4 * P.referenceLog j a ≤ P.referenceLog j b := by
  have hrate' : ∀ u, a < u → u < b →
      (1 / 2) * P.referenceLog j u ≤ P.rate j u := by
    intro u hu hv
    rw [one_div, mul_comm, ← div_eq_mul_inv]
    exact hrate u hu hv
  have hmul := referenceLog_relative_growth P j hab hrate'
  have hlog : Real.log 4 ≤ (1 / 2) * (b - a) := by
    have htwo : (0 : ℝ) < 2 := by norm_num
    have hdiv : Real.log 4 ≤ (b - a) / 2 :=
      (le_div_iff₀ htwo).mpr (by simpa [mul_comm] using hgap)
    calc
      Real.log 4 ≤ (b - a) / 2 := hdiv
      _ = (1 / 2) * (b - a) := by rw [div_eq_mul_inv, mul_comm, ← one_div]
  have hexp : (4 : ℝ) ≤ Real.exp ((1 / 2) * (b - a)) := by
    have h4 : (0 : ℝ) < 4 := by norm_num
    calc
      (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log h4).symm
      _ ≤ Real.exp ((1 / 2) * (b - a)) := Real.exp_le_exp.mpr hlog
  calc
    4 * P.referenceLog j a
        ≤ Real.exp ((1 / 2) * (b - a)) * P.referenceLog j a :=
          mul_le_mul_of_nonneg_right hexp hpos
    _ = P.referenceLog j a * Real.exp ((1 / 2) * (b - a)) := mul_comm _ _
    _ ≤ P.referenceLog j b := hmul

#print axioms referenceLog_mul_growth
#print axioms referenceLog_factor_four
#print axioms referenceLog_exp_increment
#print axioms referenceLog_factor_four_of_exp_rate
#print axioms smallest_log_factor_four
#print axioms smallest_interval_factor_four
#print axioms referenceLog_relative_growth
#print axioms referenceLog_factor_four_of_half_rate

end Hilbert16.RootTargets
