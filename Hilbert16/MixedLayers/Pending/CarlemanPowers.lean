import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Exponential
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.MixedLayers.CarlemanBasic
/-!
# Powers of a scalar solution solve the Carleman system
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set MeasureTheory

private lemma tsum_rate_pow_add {ι : Type} (arity : ι → ℕ) (rate : ι → ℝ → ℂ)
    (y : ℝ → ℂ) (k : ℕ) (s : ℝ) :
    (∑' e, rate e s * y s ^ (k + arity e)) = y s ^ k * ∑' e, rate e s * y s ^ arity e := by
  have h : (fun e => rate e s * y s ^ (k + arity e)) =
      (fun e => y s ^ k * (rate e s * y s ^ arity e)) := by
    ext e
    rw [pow_add]
    ring
  rw [h, tsum_mul_left]

private lemma hasDerivAt_exp_c (c : ℝ) (s : ℝ) :
    HasDerivAt (fun s => (Real.exp (c * s) : ℂ)) ((c : ℂ) * (Real.exp (c * s) : ℂ)) s := by
  have h1 : HasDerivAt (fun s => c * s) c s := by
    simpa using (hasDerivAt_id' s).const_mul c
  have h2 : HasDerivAt Real.exp (Real.exp (c * s)) (c * s) := Real.hasDerivAt_exp (c * s)
  have h3 : HasDerivAt (fun s => Real.exp (c * s)) (Real.exp (c * s) * c) s := h2.comp s h1
  have h4 := h3.ofReal_comp
  have heq : (↑(Real.exp (c * s) * c) : ℂ) = (c : ℂ) * (Real.exp (c * s) : ℂ) := by
    push_cast
    ring
  rw [heq] at h4
  exact h4

private lemma hasDerivAt_pow_y (y : ℝ → ℂ) (y' : ℂ) (s : ℝ) (k : ℕ)
    (hy : HasDerivAt y y' s) :
    HasDerivAt (fun s => y s ^ (k + 1)) (((k : ℂ) + 1) * y s ^ k * y') s := by
  have h := hy.pow (k + 1)
  have heq : ((k + 1 : ℕ) : ℂ) * y s ^ (k + 1 - 1) * y' = (((k : ℂ) + 1) * y s ^ k * y') := by
    rw [Nat.add_sub_cancel]
    push_cast
    rfl
  rw [heq] at h
  exact h

private lemma hasDerivAt_carleman_aux {ι : Type} (arity : ι → ℕ) (rate : ι → ℝ → ℂ) (ω : ℝ)
    (y : ℝ → ℂ) (k : ℕ) (s : ℝ)
    (hyd : HasDerivAt y (-(ω : ℂ) * y s + ∑' e, rate e s * y s ^ arity e) s) :
    HasDerivAt (fun s => (Real.exp ((((k : ℝ) + 1) * ω) * s) : ℂ) * y s ^ (k + 1))
      ((Real.exp ((((k : ℝ) + 1) * ω) * s) : ℂ) *
        (((k : ℂ) + 1) * ∑' e, rate e s * y s ^ (k + arity e))) s := by
  set c : ℝ := ((k : ℝ) + 1) * ω
  have h1 : HasDerivAt (fun s => (Real.exp (c * s) : ℂ)) ((c : ℂ) * (Real.exp (c * s) : ℂ)) s :=
    hasDerivAt_exp_c c s
  have h2 : HasDerivAt (fun s => y s ^ (k + 1))
      (((k : ℂ) + 1) * y s ^ k * (-(ω : ℂ) * y s + ∑' e, rate e s * y s ^ arity e)) s :=
    hasDerivAt_pow_y y _ s k hyd
  have h3 := h1.mul h2
  have htsum : (∑' e, rate e s * y s ^ (k + arity e)) =
      y s ^ k * ∑' e, rate e s * y s ^ arity e :=
    tsum_rate_pow_add arity rate y k s
  have hpow : y s ^ (k + 1) = y s ^ k * y s := by
    rw [pow_succ]
  have hc : (c : ℂ) = ((k : ℂ) + 1) * (ω : ℂ) := by
    dsimp [c]
    push_cast
    rfl
  have heq : ((c : ℂ) * (Real.exp (c * s) : ℂ)) * y s ^ (k + 1) +
      (Real.exp (c * s) : ℂ) * (((k : ℂ) + 1) * y s ^ k * (-(ω : ℂ) * y s + ∑' e, rate e s * y s ^ arity e)) =
      (Real.exp (c * s) : ℂ) * (((k : ℂ) + 1) * ∑' e, rate e s * y s ^ (k + arity e)) := by
    rw [htsum, hpow, hc]
    ring
  rw [heq] at h3
  exact h3

private lemma continuous_exp_factor (c t : ℝ) :
    Continuous (fun s : ℝ => (Real.exp (-c * (t - s)) : ℂ)) := by
  have h1 : Continuous (fun s : ℝ => -c * (t - s)) := by
    exact continuous_const.mul (continuous_const.sub continuous_id)
  have h2 : Continuous (fun s : ℝ => Real.exp (-c * (t - s))) :=
    Real.continuous_exp.comp h1
  exact Complex.continuous_ofReal.comp h2

private lemma continuous_exp_cs (c : ℝ) :
    Continuous (fun s : ℝ => (Real.exp (c * s) : ℂ)) := by
  have h1 : Continuous (fun s : ℝ => c * s) := continuous_const.mul continuous_id
  have h2 : Continuous (fun s : ℝ => Real.exp (c * s)) := Real.continuous_exp.comp h1
  exact Complex.continuous_ofReal.comp h2

private lemma exp_neg_mul_exp_eq (c t s : ℝ) :
    (Real.exp (-c * t) : ℂ) * (Real.exp (c * s) : ℂ) =
    (Real.exp (-(c * (t - s))) : ℂ) := by
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

private lemma exp_neg_mul_exp_cancel (c t : ℝ) :
    (Real.exp (-c * t) : ℂ) * (Real.exp (c * t) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  have : -c * t + c * t = 0 := by ring
  rw [this, Real.exp_zero, Complex.ofReal_one]

private lemma exp_pow_eq (ω t : ℝ) (k : ℕ) (y0 : ℂ) :
    ((Real.exp (-(ω * t)) : ℂ) * y0) ^ (k + 1) =
    (Real.exp (-(((k : ℝ) + 1) * ω) * t) : ℂ) * y0 ^ (k + 1) := by
  rw [mul_pow]
  congr 1
  rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

/- Proof sketch. Write `g s = ∑' e, rate e s * y s ^ arity e`, continuous on `[0,1]`, so
`y' = -ω y + g` there and `y` is continuous on `[0,1]` (`HasDerivAt.continuousAt`). For
`s ∈ [0,1]`, `∑' e, rate e s * y s ^ (k + arity e) = y s ^ k * g s` (`pow_add`,
`tsum_mul_left`, summability from `hsum`). Put `c = (k + 1) * ω` and
`h s = exp (c s) * y s ^ (k+1)`. Then `h' s = exp (c s) * (k+1) * y s ^ k * (y' s + ω y s)
= exp (c s) * (k+1) * y s ^ k * g s` on `[0,1]` (`HasDerivAt.mul`, `HasDerivAt.pow`,
`Real.hasDerivAt_exp` cast to `ℂ` via `HasDerivAt.ofReal_comp`). This derivative is continuous
on `[0,1]`, so for `t ∈ [0,1]` FTC (`intervalIntegral.integral_eq_sub_of_hasDerivAt`, using
`uIcc 0 t ⊆ Icc 0 1`) gives `h t - h 0 = ∫ s in 0..t, h' s`. Multiply by `exp (-c t)` and move it
inside the integral (`intervalIntegral.integral_const_mul`; `exp (-c t) exp (c s) =
exp (-c (t - s))`). `h 0 = y 0 ^ (k+1)` and `exp (-c t) y 0^(k+1) = (exp (-(ω t)) y 0)^(k+1)`
(`Real.exp_nat_mul`/`mul_pow`). Integrability: the integrand is continuous on `uIcc 0 t`
(`ContinuousOn.intervalIntegrable`). -/
/-- The powers of a scalar solution of `y' = -ω y + ∑ rate e * y ^ arity e`
satisfy the Carleman integral system. -/
theorem carleman_solution_pow {ι : Type} (arity : ι → ℕ) (rate : ι → ℝ → ℂ) (ω : ℝ)
    (y : ℝ → ℂ)
    (hyd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt y (-(ω : ℂ) * y t + ∑' e, rate e t * y t ^ arity e) t)
    (hsum : ∀ t ∈ Icc (0 : ℝ) 1, Summable (fun e => rate e t * y t ^ arity e))
    (hcont : ContinuousOn (fun t => ∑' e, rate e t * y t ^ arity e) (Icc 0 1)) :
    ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (fun s => (Real.exp (-(((k : ℝ) + 1) * ω * (t - s))) : ℂ) *
        (((k : ℂ) + 1) * ∑' e, rate e s * y s ^ (k + arity e))) volume 0 t ∧
      y t ^ (k + 1) = ((Real.exp (-(ω * t)) : ℂ) * y 0) ^ (k + 1) +
        ∫ s in (0 : ℝ)..t, (Real.exp (-(((k : ℝ) + 1) * ω * (t - s))) : ℂ) *
          (((k : ℂ) + 1) * ∑' e, rate e s * y s ^ (k + arity e)) := by
  have _ := hsum
  intro k t ht
  have ht0 : (0 : ℝ) ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have huIcc : uIcc (0 : ℝ) t = Icc 0 t := uIcc_of_le ht0
  have huIcc_sub : uIcc (0 : ℝ) t ⊆ Icc 0 1 := by
    rw [huIcc]
    exact Icc_subset_Icc_right ht1
  have hycont : ContinuousOn y (Icc 0 1) := fun s hs =>
    (hyd s hs).continuousAt.continuousWithinAt
  have hprodcont : ContinuousOn (fun s => y s ^ k * ∑' e, rate e s * y s ^ arity e) (Icc 0 1) :=
    (hycont.pow k).mul hcont
  have hGeq : EqOn (fun s => ((k : ℂ) + 1) * ∑' e, rate e s * y s ^ (k + arity e))
      (fun s => ((k : ℂ) + 1) * (y s ^ k * ∑' e, rate e s * y s ^ arity e)) (Icc 0 1) := by
    intro s _
    dsimp
    rw [tsum_rate_pow_add arity rate y k s]
  have hGcont : ContinuousOn (fun s => ((k : ℂ) + 1) * ∑' e, rate e s * y s ^ (k + arity e)) (Icc 0 1) :=
    (continuousOn_const.mul hprodcont).congr hGeq
  set c : ℝ := ((k : ℝ) + 1) * ω
  have heq_arg (s : ℝ) : -(((k : ℝ) + 1) * ω * (t - s)) = -c * (t - s) := by
    dsimp [c]
    ring
  have hexpcont : Continuous (fun s : ℝ => (Real.exp (-(((k : ℝ) + 1) * ω * (t - s))) : ℂ)) := by
    have he : (fun s : ℝ => (Real.exp (-(((k : ℝ) + 1) * ω * (t - s))) : ℂ)) =
        (fun s : ℝ => (Real.exp (-c * (t - s)) : ℂ)) := by
      ext s
      congr 2
      exact heq_arg s
    rw [he]
    exact continuous_exp_factor c t
  set F := fun s => (Real.exp (-(((k : ℝ) + 1) * ω * (t - s))) : ℂ) *
    (((k : ℂ) + 1) * ∑' e, rate e s * y s ^ (k + arity e))
  have hFcont : ContinuousOn F (Icc 0 1) := hexpcont.continuousOn.mul hGcont
  have hintF : IntervalIntegrable F volume 0 t := (hFcont.mono huIcc_sub).intervalIntegrable
  refine ⟨hintF, ?_⟩
  set h := fun s => (Real.exp (c * s) : ℂ) * y s ^ (k + 1)
  set h' := fun s => (Real.exp (c * s) : ℂ) * (((k : ℂ) + 1) * ∑' e, rate e s * y s ^ (k + arity e))
  have hh'cont : ContinuousOn h' (Icc 0 1) := (continuous_exp_cs c).continuousOn.mul hGcont
  have hintexp : IntervalIntegrable h' volume 0 t := (hh'cont.mono huIcc_sub).intervalIntegrable
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt h (h' s) s := by
    intro s hs
    exact hasDerivAt_carleman_aux arity rate ω y k s (hyd s (huIcc_sub hs))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hintexp
  have h_int_add : h t = h 0 + ∫ s in (0 : ℝ)..t, h' s := by
    rw [hFTC]
    abel
  set E_t := (Real.exp (-c * t) : ℂ)
  have hmul : E_t * h t = E_t * h 0 + E_t * ∫ s in (0 : ℝ)..t, h' s := by
    rw [← mul_add, ← h_int_add]
  have hLHS : E_t * h t = y t ^ (k + 1) := by
    dsimp [E_t, h]
    rw [← mul_assoc, exp_neg_mul_exp_cancel c t, one_mul]
  have hRHS1 : E_t * h 0 = ((Real.exp (-(ω * t)) : ℂ) * y 0) ^ (k + 1) := by
    dsimp [E_t, h]
    have hc0 : c * 0 = 0 := by ring
    rw [hc0, Real.exp_zero, Complex.ofReal_one, one_mul]
    exact (exp_pow_eq ω t k (y 0)).symm
  have hRHS2 : E_t * ∫ s in (0 : ℝ)..t, h' s = ∫ s in (0 : ℝ)..t, F s := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp [E_t, h', F]
    rw [← mul_assoc, exp_neg_mul_exp_eq c t s]
  rw [hLHS, hRHS1, hRHS2] at hmul
  exact hmul

end Hilbert16.MixedLayers
