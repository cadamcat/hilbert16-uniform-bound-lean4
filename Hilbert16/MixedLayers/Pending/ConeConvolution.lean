import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Elimination.MixedTrees.ExponentialConvolution
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# Exponential divided differences on a narrow cone
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- One Duhamel step on a segment: `L ∫₀¹ exp(-a L t) F(L (1-t)) dt`. -/
private def coneStep (a : ℂ) (F : ℂ → ℂ) (L : ℂ) : ℂ :=
  L * ∫ t in (0 : ℝ)..1, Complex.exp (-a * (L * (t : ℂ))) * F (L * (1 - (t : ℂ)))

private lemma exponentialConvolution_one' (a L : ℂ) :
    exponentialConvolution [a] L = Complex.exp (-a * L) := rfl

private lemma exponentialConvolution_cons_cons' (a b : ℂ) (tail : List ℂ) (L : ℂ) :
    exponentialConvolution (a :: b :: tail) L =
      coneStep a (exponentialConvolution (b :: tail)) L := rfl

private lemma exponentialConvolution_cons_of_ne_nil (a : ℂ) (l : List ℂ) (hl : l ≠ []) (L : ℂ) :
    exponentialConvolution (a :: l) L = coneStep a (exponentialConvolution l) L := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b tail => exact exponentialConvolution_cons_cons' a b tail L

private lemma integral_one_sub_pow' (r : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ r = 1 / ((r : ℝ) + 1) := by
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
    (fun t : ℝ => t ^ r) (1 : ℝ)
  simp only [sub_self, sub_zero, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero r)] at h
  rw [h]

private lemma coneStep_norm_le (a : ℂ) (F : ℂ → ℂ) (L : ℂ) (r : ℕ) (μ : ℝ)
    (ha : μ ≤ (a * L).re)
    (hF : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ‖F (L * (1 - (t : ℂ)))‖ ≤ ‖L‖ ^ r * (1 - t) ^ r * Real.exp (-((1 - t) * μ)) / (r.factorial : ℝ)) :
    ‖coneStep a F L‖ ≤ ‖L‖ ^ (r + 1) * Real.exp (-μ) / ((r + 1).factorial : ℝ) := by
  have hpt : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖Complex.exp (-a * (L * (t : ℂ))) * F (L * (1 - (t : ℂ)))‖ ≤
        ‖L‖ ^ r * (1 - t) ^ r * Real.exp (-μ) / (r.factorial : ℝ) := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : t ≤ 1 := ht.2
    have h1t : 0 ≤ 1 - t := by linarith
    have hre : (-a * (L * (t : ℂ))).re = -(t * (a * L).re) := by
      simp [Complex.mul_re, Complex.mul_im]
      ring
    have hnorm : ‖Complex.exp (-a * (L * (t : ℂ)))‖ = Real.exp (-(t * (a * L).re)) := by
      rw [Complex.norm_exp, hre]
    have hF' := hF t ht0 ht1
    have hexp : Real.exp (-(t * (a * L).re)) * Real.exp (-((1 - t) * μ)) ≤ Real.exp (-μ) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ha)]
    calc ‖Complex.exp (-a * (L * (t : ℂ))) * F (L * (1 - (t : ℂ)))‖
        = ‖Complex.exp (-a * (L * (t : ℂ)))‖ * ‖F (L * (1 - (t : ℂ)))‖ := norm_mul _ _
      _ ≤ Real.exp (-(t * (a * L).re)) *
            (‖L‖ ^ r * (1 - t) ^ r * Real.exp (-((1 - t) * μ)) / (r.factorial : ℝ)) := by
          rw [hnorm]
          exact mul_le_mul_of_nonneg_left hF' (Real.exp_pos _).le
      _ = (‖L‖ ^ r * (1 - t) ^ r / (r.factorial : ℝ)) *
            (Real.exp (-(t * (a * L).re)) * Real.exp (-((1 - t) * μ))) := by ring
      _ ≤ (‖L‖ ^ r * (1 - t) ^ r / (r.factorial : ℝ)) * Real.exp (-μ) := by
          apply mul_le_mul_of_nonneg_left hexp
          exact div_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg h1t _))
            (Nat.cast_nonneg _)
      _ = ‖L‖ ^ r * (1 - t) ^ r * Real.exp (-μ) / (r.factorial : ℝ) := by ring
  have hcont : Continuous (fun t : ℝ => (‖L‖ ^ r * Real.exp (-μ) / (r.factorial : ℝ)) * (1 - t) ^ r) := by
    fun_prop
  have hint : ‖∫ t in (0 : ℝ)..1, Complex.exp (-a * (L * (t : ℂ))) * F (L * (1 - (t : ℂ)))‖ ≤
      ∫ t in (0 : ℝ)..1, (‖L‖ ^ r * Real.exp (-μ) / (r.factorial : ℝ)) * (1 - t) ^ r := by
    apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    · exact MeasureTheory.ae_of_all _ (fun t ht => by
        have h := hpt t ht
        calc _ ≤ _ := h
          _ = _ := by ring)
    · exact hcont.intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul, integral_one_sub_pow'] at hint
  have hfac : ((r + 1).factorial : ℝ) = ((r : ℝ) + 1) * (r.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  unfold coneStep
  rw [norm_mul, hfac]
  calc ‖L‖ * ‖∫ t in (0 : ℝ)..1, Complex.exp (-a * (L * (t : ℂ))) * F (L * (1 - (t : ℂ)))‖
      ≤ ‖L‖ * ((‖L‖ ^ r * Real.exp (-μ) / (r.factorial : ℝ)) * (1 / ((r : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hint (norm_nonneg _)
    _ = ‖L‖ ^ (r + 1) * Real.exp (-μ) / (((r : ℝ) + 1) * (r.factorial : ℝ)) := by
        have hr1 : ((r : ℝ) + 1) ≠ 0 := by positivity
        have hr2 : (r.factorial : ℝ) ≠ 0 := by positivity
        field_simp
        ring

/-- Hermite-type bound for the Duhamel convolution: if all `z * L` for the `r + 1` costs `z` have
real part at least `μ`, then the convolution is at most `|L|^r e^{-μ} / r!`. -/
private lemma exponentialConvolution_norm_le (r : ℕ) :
    ∀ (c : List ℂ), c.length = r + 1 → ∀ (L : ℂ) (μ : ℝ), (∀ z ∈ c, μ ≤ (z * L).re) →
      ‖exponentialConvolution c L‖ ≤ ‖L‖ ^ r * Real.exp (-μ) / (r.factorial : ℝ) := by
  induction r with
  | zero =>
    intro c hc L μ hμ
    rcases c with _ | ⟨a, _ | ⟨b, tail⟩⟩
    · simp only [List.length_nil] at hc
      omega
    · rw [exponentialConvolution_one', Complex.norm_exp]
      have ha := hμ a (by simp)
      have hre : (-a * L).re = -(a * L).re := by simp [Complex.mul_re]
      simp only [Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, one_mul]
      apply Real.exp_le_exp.mpr
      rw [hre]
      linarith
    · simp only [List.length_cons] at hc
      omega
  | succ n ih =>
    intro c hc L μ hμ
    rcases c with _ | ⟨a, _ | ⟨b, tail⟩⟩
    · simp only [List.length_nil] at hc
      omega
    · simp only [List.length_cons, List.length_nil] at hc
      omega
    · rw [exponentialConvolution_cons_cons']
      apply coneStep_norm_le a _ L n μ (hμ a (by simp))
      intro t ht0 ht1
      have hlen : (b :: tail).length = n + 1 := by
        simp only [List.length_cons] at hc ⊢
        omega
      have hμt : ∀ z ∈ b :: tail, (1 - t) * μ ≤ (z * (L * (1 - (t : ℂ)))).re := by
        intro z hz
        have h1 : (z * (L * (1 - (t : ℂ)))).re = (1 - t) * (z * L).re := by
          have : z * (L * (1 - (t : ℂ))) = ((1 - t : ℝ) : ℂ) * (z * L) := by
            push_cast
            ring
          rw [this, Complex.re_ofReal_mul]
        rw [h1]
        exact mul_le_mul_of_nonneg_left (hμ z (by simp [hz])) (by linarith)
      have hnorm : ‖L * (1 - (t : ℂ))‖ = ‖L‖ * (1 - t) := by
        rw [norm_mul]
        have : (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have h := ih (b :: tail) hlen (L * (1 - (t : ℂ))) ((1 - t) * μ) hμt
      rw [hnorm, mul_pow] at h
      exact h

/-- Fundamental theorem for `d ∫₀^σ exp(-d t) dt`. -/
private lemma ftc_exp_mul (d : ℂ) (σ : ℝ) :
    d * ∫ t in (0 : ℝ)..σ, Complex.exp (-d * (t : ℂ)) = 1 - Complex.exp (-d * (σ : ℂ)) := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) σ,
      HasDerivAt (fun t : ℝ => -Complex.exp (-d * (t : ℂ))) (d * Complex.exp (-d * (x : ℂ))) x := by
    intro x _
    have hc : HasDerivAt (fun z : ℂ => Complex.exp (-d * z))
        (Complex.exp (-d * (x : ℂ)) * (-d)) (x : ℂ) := by
      have h1 : HasDerivAt (fun z : ℂ => -d * z) (-d) (x : ℂ) := by
        simpa using (hasDerivAt_id (x : ℂ)).const_mul (-d)
      exact h1.cexp
    have hr := (hc.comp_ofReal).neg
    convert hr using 1
    ring
  have hint : IntervalIntegrable (fun t : ℝ => d * Complex.exp (-d * (t : ℂ)))
      MeasureTheory.volume 0 σ := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [← intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp
  ring

/-- The Newton identity for the two-cost list `[x, y]`. -/
private lemma newton_nil (x y L : ℂ) :
    (x - y) * exponentialConvolution [x, y] L = Complex.exp (-y * L) - Complex.exp (-x * L) := by
  have h2 : exponentialConvolution [x, y] L = L * ∫ t in (0 : ℝ)..1,
      Complex.exp (-y * L) * Complex.exp (-((x - y) * L) * (t : ℂ)) := by
    rw [exponentialConvolution_cons_cons']
    unfold coneStep
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    simp only [exponentialConvolution_one']
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  have key : Complex.exp (-y * L) * Complex.exp (-((x - y) * L) * ((1 : ℝ) : ℂ)) =
      Complex.exp (-x * L) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hd := ftc_exp_mul ((x - y) * L) 1
  rw [h2, intervalIntegral.integral_const_mul]
  calc (x - y) * (L * (Complex.exp (-y * L) *
          ∫ t in (0 : ℝ)..1, Complex.exp (-((x - y) * L) * (t : ℂ))))
      = Complex.exp (-y * L) * (((x - y) * L) *
          ∫ t in (0 : ℝ)..1, Complex.exp (-((x - y) * L) * (t : ℂ))) := by ring
    _ = Complex.exp (-y * L) * (1 - Complex.exp (-((x - y) * L) * ((1 : ℝ) : ℂ))) := by
        rw [hd]
    _ = Complex.exp (-y * L) - Complex.exp (-x * L) := by
        rw [mul_sub, mul_one, key]

private lemma continuous_coneStep (a : ℂ) (F : ℂ → ℂ) (hF : Continuous F) :
    Continuous (coneStep a F) := by
  unfold coneStep
  apply Continuous.mul continuous_id
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (L : ℂ) (t : ℝ) => Complex.exp (-a * (L * (t : ℂ))) * F (L * (1 - (t : ℂ)))) ?_ 0 1
  show Continuous (fun p : ℂ × ℝ => Complex.exp (-a * (p.1 * (p.2 : ℂ))) *
    F (p.1 * (1 - (p.2 : ℂ))))
  apply Continuous.mul
  · fun_prop
  · exact hF.comp (by fun_prop)

private lemma continuous_exponentialConvolution (l : List ℂ) :
    Continuous (fun L : ℂ => exponentialConvolution l L) := by
  induction l with
  | nil =>
    have : (fun L : ℂ => exponentialConvolution [] L) = fun _ => (0 : ℂ) := by
      funext L
      rfl
    rw [this]
    exact continuous_const
  | cons a l ih =>
    cases l with
    | nil =>
      have : (fun L : ℂ => exponentialConvolution [a] L) = fun L => Complex.exp (-a * L) := by
        funext L
        exact exponentialConvolution_one' a L
      rw [this]
      fun_prop
    | cons b tail =>
      have : (fun L : ℂ => exponentialConvolution (a :: b :: tail) L) =
          coneStep a (exponentialConvolution (b :: tail)) := by
        funext L
        exact exponentialConvolution_cons_cons' a b tail L
      rw [this]
      exact continuous_coneStep a _ ih

/-- Scaling of a segment integral: `w ∫₀¹ f(w u) du = ∫₀ʷ f`. -/
private lemma real_scale_integral (f : ℝ → ℂ) (w : ℝ) :
    (w : ℂ) * ∫ u in (0 : ℝ)..1, f (w * u) = ∫ u in (0 : ℝ)..w, f u := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1) f w
  rw [mul_zero, mul_one, Complex.real_smul] at h
  exact h

/-- Reflection of a unit-interval integral. -/
private lemma integral_one_sub_arg (f : ℝ → ℂ) :
    ∫ p in (0 : ℝ)..1, f (1 - p) = ∫ t in (0 : ℝ)..1, f t := by
  simp [intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1) f (1 : ℝ)]

/-- The Duhamel step with the reflected parametrisation. -/
private lemma coneStep_reflect (a : ℂ) (F : ℂ → ℂ) (L : ℂ) :
    coneStep a F L = L * ∫ p in (0 : ℝ)..1,
      Complex.exp (-a * (L * (1 - (p : ℂ)))) * F (L * (p : ℂ)) := by
  unfold coneStep
  congr 1
  refine (integral_one_sub_arg (fun t : ℝ => Complex.exp (-a * (L * (t : ℂ))) *
    F (L * (1 - (t : ℂ))))).symm.trans ?_
  apply intervalIntegral.integral_congr
  intro p _
  simp only
  push_cast
  rw [sub_sub_cancel]

/-- The Duhamel step on the segment `[0, L w]`, parametrised by the segment `[0, w]` in `ℝ`. -/
private lemma coneStep_ofReal_mul (y : ℂ) (F : ℂ → ℂ) (L : ℂ) (w : ℝ) :
    coneStep y F (L * (w : ℂ)) = L * ∫ u in (0 : ℝ)..w,
      Complex.exp (-y * (L * ((w : ℂ) - (u : ℂ)))) * F (L * (u : ℂ)) := by
  have h1 : ∫ t in (0 : ℝ)..1, Complex.exp (-y * ((L * (w : ℂ)) * (t : ℂ))) *
      F ((L * (w : ℂ)) * (1 - (t : ℂ))) =
      ∫ t in (0 : ℝ)..1, Complex.exp (-y * (L * ((w : ℂ) - ((w * (1 - t) : ℝ) : ℂ)))) *
        F (L * ((w * (1 - t) : ℝ) : ℂ)) := by
    apply intervalIntegral.integral_congr
    intro t _
    simp only
    have e1 : -y * ((L * (w : ℂ)) * (t : ℂ)) =
        -y * (L * ((w : ℂ) - ((w * (1 - t) : ℝ) : ℂ))) := by
      push_cast; ring
    have e2 : (L * (w : ℂ)) * (1 - (t : ℂ)) = L * ((w * (1 - t) : ℝ) : ℂ) := by
      push_cast; ring
    rw [e1, e2]
  have h2 : ∫ t in (0 : ℝ)..1, Complex.exp (-y * (L * ((w : ℂ) - ((w * (1 - t) : ℝ) : ℂ)))) *
        F (L * ((w * (1 - t) : ℝ) : ℂ)) =
      ∫ s in (0 : ℝ)..1, Complex.exp (-y * (L * ((w : ℂ) - ((w * s : ℝ) : ℂ)))) *
        F (L * ((w * s : ℝ) : ℂ)) :=
    integral_one_sub_arg (fun s : ℝ => Complex.exp (-y * (L * ((w : ℂ) - ((w * s : ℝ) : ℂ)))) *
      F (L * ((w * s : ℝ) : ℂ)))
  unfold coneStep
  rw [h1, h2, mul_assoc]
  exact congrArg (fun z => L * z) (real_scale_integral (fun u : ℝ =>
    Complex.exp (-y * (L * ((w : ℂ) - (u : ℂ)))) * F (L * (u : ℂ))) w)

/-- Exponential integral identity on a segment:
`(x - y) L ∫₀ᵛ e^{-xLt} e^{-yL(v-t)} dt = e^{-yLv} - e^{-xLv}`. -/
private lemma seg_identity (x y L : ℂ) (v : ℝ) :
    (x - y) * L * ∫ t in (0 : ℝ)..v,
      Complex.exp (-x * (L * (t : ℂ))) * Complex.exp (-y * (L * ((v : ℂ) - (t : ℂ)))) =
      Complex.exp (-y * (L * (v : ℂ))) - Complex.exp (-x * (L * (v : ℂ))) := by
  have hpt : ∀ t : ℝ, Complex.exp (-x * (L * (t : ℂ))) *
      Complex.exp (-y * (L * ((v : ℂ) - (t : ℂ)))) =
      Complex.exp (-y * (L * (v : ℂ))) * Complex.exp ((y - x) * L * (t : ℂ)) := by
    intro t
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  have hint : ∫ t in (0 : ℝ)..v, Complex.exp (-x * (L * (t : ℂ))) *
      Complex.exp (-y * (L * ((v : ℂ) - (t : ℂ)))) =
      Complex.exp (-y * (L * (v : ℂ))) * ∫ t in (0 : ℝ)..v, Complex.exp ((y - x) * L * (t : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun t _ => hpt t)
  have hftc := ftc_exp_mul (-((y - x) * L)) v
  simp only [neg_neg] at hftc
  have hexp : Complex.exp (-y * (L * (v : ℂ))) * Complex.exp ((y - x) * L * (v : ℂ)) =
      Complex.exp (-x * (L * (v : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hint]
  linear_combination (Complex.exp (-y * (L * (v : ℂ)))) * hftc - hexp

/-- Triangle Fubini: integrating over `p ≤ 1 - t` in either order. -/
private lemma triangle_swap (Ψ : ℝ → ℝ → ℂ) (hΨ : Continuous fun q : ℝ × ℝ => Ψ q.1 q.2) :
    ∫ t in (0 : ℝ)..1, ∫ p in (0 : ℝ)..(1 - t), Ψ t p =
      ∫ p in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(1 - p), Ψ t p := by
  let G : ℝ → ℝ → ℂ := fun t p => (Set.Iic (1 - t)).indicator (fun q => Ψ t q) p
  have hA : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ∫ p in (0 : ℝ)..(1 - t), Ψ t p = ∫ p in (0 : ℝ)..1, G t p := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hmem : (1 - t) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h := intervalIntegral.integral_indicator (μ := MeasureTheory.volume)
      (f := fun q => Ψ t q) hmem
    simp only at h
    exact h.symm
  have hB : ∀ p ∈ Set.uIcc (0 : ℝ) 1, ∫ t in (0 : ℝ)..(1 - p), Ψ t p = ∫ t in (0 : ℝ)..1, G t p := by
    intro p hp
    rw [Set.uIcc_of_le zero_le_one] at hp
    have hmem : (1 - p) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
    have h := intervalIntegral.integral_indicator (μ := MeasureTheory.volume)
      (f := fun t => Ψ t p) hmem
    simp only at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [G, Set.indicator_apply, Set.mem_Iic]
    by_cases h1 : t ≤ 1 - p
    · have h2 : p ≤ 1 - t := by linarith
      simp [h1, h2]
    · have h2 : ¬ p ≤ 1 - t := by
        intro h3
        apply h1
        linarith
      simp [h1, h2]
  have hGeq : (fun q : ℝ × ℝ => G q.1 q.2) =
      ({q : ℝ × ℝ | q.2 ≤ 1 - q.1}).indicator (fun q => Ψ q.1 q.2) := by
    funext q
    simp only [G, Set.indicator_apply, Set.mem_Iic, Set.mem_ofPred_eq]
  have hint : MeasureTheory.IntegrableOn (fun q : ℝ × ℝ => G q.1 q.2)
      (Set.uIoc (0 : ℝ) 1 ×ˢ Set.uIoc (0 : ℝ) 1) := by
    rw [hGeq]
    have hΨi : MeasureTheory.IntegrableOn (fun q : ℝ × ℝ => Ψ q.1 q.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      hΨ.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hsub : Set.uIoc (0 : ℝ) 1 ×ˢ Set.uIoc (0 : ℝ) 1 ⊆
        Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le zero_le_one]
      exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
    have hS : MeasurableSet {q : ℝ × ℝ | q.2 ≤ 1 - q.1} :=
      measurableSet_le measurable_snd (measurable_const.sub measurable_fst)
    exact (hΨi.mono_set hsub).indicator hS
  have hswap := MeasureTheory.intervalIntegral_intervalIntegral_swap (F := G)
    (a := 0) (b := 1) (c := 0) (d := 1) hint
  calc ∫ t in (0 : ℝ)..1, ∫ p in (0 : ℝ)..(1 - t), Ψ t p
      = ∫ t in (0 : ℝ)..1, ∫ p in (0 : ℝ)..1, G t p := intervalIntegral.integral_congr hA
    _ = ∫ p in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, G t p := hswap
    _ = ∫ p in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(1 - p), Ψ t p := by
        apply intervalIntegral.integral_congr
        intro p hp
        exact (hB p hp).symm

/-- The convolution identity `(x - y) G_x G_y F = G_y F - G_x F` for the Duhamel step `G`. -/
private lemma convolution_identity (x y L : ℂ) (F : ℂ → ℂ) (hF : Continuous F) :
    (x - y) * coneStep x (coneStep y F) L = coneStep y F L - coneStep x F L := by
  have hΨc : Continuous fun q : ℝ × ℝ => Complex.exp (-x * (L * (q.1 : ℂ))) *
      (Complex.exp (-y * (L * (1 - (q.1 : ℂ) - (q.2 : ℂ)))) * F (L * (q.2 : ℂ))) := by
    apply Continuous.mul
    · fun_prop
    · apply Continuous.mul
      · fun_prop
      · exact hF.comp (by fun_prop)
  have htri := triangle_swap (fun t p : ℝ => Complex.exp (-x * (L * (t : ℂ))) *
      (Complex.exp (-y * (L * (1 - (t : ℂ) - (p : ℂ)))) * F (L * (p : ℂ)))) hΨc
  beta_reduce at htri
  have hinner : ∀ t : ℝ, coneStep y F (L * (1 - (t : ℂ))) =
      L * ∫ p in (0 : ℝ)..(1 - t),
        Complex.exp (-y * (L * (1 - (t : ℂ) - (p : ℂ)))) * F (L * (p : ℂ)) := by
    intro t
    have h := coneStep_ofReal_mul y F L (1 - t)
    push_cast at h
    exact h
  have hpt : ∀ t : ℝ, Complex.exp (-x * (L * (t : ℂ))) * coneStep y F (L * (1 - (t : ℂ))) =
      L * ∫ p in (0 : ℝ)..(1 - t), Complex.exp (-x * (L * (t : ℂ))) *
        (Complex.exp (-y * (L * (1 - (t : ℂ) - (p : ℂ)))) * F (L * (p : ℂ))) := by
    intro t
    rw [hinner t, intervalIntegral.integral_const_mul]
    ring
  have hdouble : coneStep x (coneStep y F) L = L * (L * ∫ t in (0 : ℝ)..1,
      ∫ p in (0 : ℝ)..(1 - t), Complex.exp (-x * (L * (t : ℂ))) *
        (Complex.exp (-y * (L * (1 - (t : ℂ) - (p : ℂ)))) * F (L * (p : ℂ)))) := by
    have h1 : ∫ t in (0 : ℝ)..1, Complex.exp (-x * (L * (t : ℂ))) *
          coneStep y F (L * (1 - (t : ℂ))) =
        ∫ t in (0 : ℝ)..1, L * ∫ p in (0 : ℝ)..(1 - t), Complex.exp (-x * (L * (t : ℂ))) *
          (Complex.exp (-y * (L * (1 - (t : ℂ) - (p : ℂ)))) * F (L * (p : ℂ))) :=
      intervalIntegral.integral_congr (fun t _ => hpt t)
    rw [coneStep, h1, intervalIntegral.integral_const_mul]
  have hfib : ∀ p : ℝ, ∫ t in (0 : ℝ)..(1 - p), Complex.exp (-x * (L * (t : ℂ))) *
      (Complex.exp (-y * (L * (1 - (t : ℂ) - (p : ℂ)))) * F (L * (p : ℂ))) =
      (∫ t in (0 : ℝ)..(1 - p), Complex.exp (-x * (L * (t : ℂ))) *
        Complex.exp (-y * (L * (((1 - p : ℝ) : ℂ) - (t : ℂ))))) * F (L * (p : ℂ)) := by
    intro p
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro t _
    simp only
    push_cast
    ring_nf
  have hfinal : coneStep x (coneStep y F) L = L * (L * ∫ p in (0 : ℝ)..1,
      (∫ t in (0 : ℝ)..(1 - p), Complex.exp (-x * (L * (t : ℂ))) *
        Complex.exp (-y * (L * (((1 - p : ℝ) : ℂ) - (t : ℂ))))) * F (L * (p : ℂ))) := by
    rw [hdouble, htri]
    congr 2
    apply intervalIntegral.integral_congr
    intro p _
    simp only
    exact hfib p
  have hseg : ∀ p : ℝ, (x - y) * L * (∫ t in (0 : ℝ)..(1 - p), Complex.exp (-x * (L * (t : ℂ))) *
      Complex.exp (-y * (L * (((1 - p : ℝ) : ℂ) - (t : ℂ))))) =
      Complex.exp (-y * (L * (1 - (p : ℂ)))) - Complex.exp (-x * (L * (1 - (p : ℂ)))) := by
    intro p
    have h := seg_identity x y L (1 - p)
    push_cast at h ⊢
    linear_combination h
  have hEy : Continuous fun p : ℝ => Complex.exp (-y * (L * (1 - (p : ℂ)))) * F (L * (p : ℂ)) := by
    apply Continuous.mul
    · fun_prop
    · exact hF.comp (by fun_prop)
  have hEx : Continuous fun p : ℝ => Complex.exp (-x * (L * (1 - (p : ℂ)))) * F (L * (p : ℂ)) := by
    apply Continuous.mul
    · fun_prop
    · exact hF.comp (by fun_prop)
  rw [hfinal, coneStep_reflect y F L, coneStep_reflect x F L, ← mul_sub,
    ← intervalIntegral.integral_sub (hEy.intervalIntegrable 0 1) (hEx.intervalIntegrable 0 1)]
  have key : ∀ p : ℝ, (x - y) * L * ((∫ t in (0 : ℝ)..(1 - p), Complex.exp (-x * (L * (t : ℂ))) *
      Complex.exp (-y * (L * (((1 - p : ℝ) : ℂ) - (t : ℂ))))) * F (L * (p : ℂ))) =
      Complex.exp (-y * (L * (1 - (p : ℂ)))) * F (L * (p : ℂ)) -
        Complex.exp (-x * (L * (1 - (p : ℂ)))) * F (L * (p : ℂ)) := by
    intro p
    rw [← mul_assoc, hseg p]
    ring
  have hI : ∫ p in (0 : ℝ)..1, (x - y) * L * ((∫ t in (0 : ℝ)..(1 - p),
      Complex.exp (-x * (L * (t : ℂ))) * Complex.exp (-y * (L * (((1 - p : ℝ) : ℂ) - (t : ℂ))))) *
        F (L * (p : ℂ))) =
      (x - y) * L * ∫ p in (0 : ℝ)..1, (∫ t in (0 : ℝ)..(1 - p),
        Complex.exp (-x * (L * (t : ℂ))) * Complex.exp (-y * (L * (((1 - p : ℝ) : ℂ) - (t : ℂ))))) *
          F (L * (p : ℂ)) :=
    intervalIntegral.integral_const_mul _ _
  have hI2 : ∫ p in (0 : ℝ)..1, (x - y) * L * ((∫ t in (0 : ℝ)..(1 - p),
      Complex.exp (-x * (L * (t : ℂ))) * Complex.exp (-y * (L * (((1 - p : ℝ) : ℂ) - (t : ℂ))))) *
        F (L * (p : ℂ))) =
      ∫ p in (0 : ℝ)..1, (Complex.exp (-y * (L * (1 - (p : ℂ)))) * F (L * (p : ℂ)) -
        Complex.exp (-x * (L * (1 - (p : ℂ)))) * F (L * (p : ℂ))) :=
    intervalIntegral.integral_congr (fun p _ => key p)
  calc (x - y) * (L * (L * ∫ p in (0 : ℝ)..1, (∫ t in (0 : ℝ)..(1 - p),
        Complex.exp (-x * (L * (t : ℂ))) * Complex.exp (-y * (L * (((1 - p : ℝ) : ℂ) - (t : ℂ))))) *
          F (L * (p : ℂ))))
      = L * ((x - y) * L * ∫ p in (0 : ℝ)..1, (∫ t in (0 : ℝ)..(1 - p),
        Complex.exp (-x * (L * (t : ℂ))) * Complex.exp (-y * (L * (((1 - p : ℝ) : ℂ) - (t : ℂ))))) *
          F (L * (p : ℂ))) := by ring
    _ = L * ∫ p in (0 : ℝ)..1, (x - y) * L * ((∫ t in (0 : ℝ)..(1 - p),
        Complex.exp (-x * (L * (t : ℂ))) * Complex.exp (-y * (L * (((1 - p : ℝ) : ℂ) - (t : ℂ))))) *
          F (L * (p : ℂ))) := by rw [hI]
    _ = L * ∫ p in (0 : ℝ)..1, (Complex.exp (-y * (L * (1 - (p : ℂ)))) * F (L * (p : ℂ)) -
        Complex.exp (-x * (L * (1 - (p : ℂ)))) * F (L * (p : ℂ))) := by rw [hI2]

/-- The Newton identity `(x - y) E(x y T) = E(y T) - E(x T)` for the Duhamel convolution. -/
private lemma newton_identity (x y : ℂ) (T : List ℂ) (L : ℂ) :
    (x - y) * exponentialConvolution (x :: y :: T) L =
      exponentialConvolution (y :: T) L - exponentialConvolution (x :: T) L := by
  cases T with
  | nil =>
    rw [exponentialConvolution_one', exponentialConvolution_one']
    exact newton_nil x y L
  | cons c T' =>
    have hF := continuous_exponentialConvolution (c :: T')
    have hfun : exponentialConvolution (y :: c :: T') =
        coneStep y (exponentialConvolution (c :: T')) := by
      funext M
      exact exponentialConvolution_cons_cons' y c T' M
    rw [exponentialConvolution_cons_cons' x y (c :: T') L, hfun,
      exponentialConvolution_cons_cons' x c T' L]
    exact convolution_identity x y L _ hF

/-- Two adjacent costs may be swapped: the convolution is symmetric in its first two entries. -/
private lemma swap_pair (x y : ℂ) (T : List ℂ) (L : ℂ) :
    exponentialConvolution (x :: y :: T) L = exponentialConvolution (y :: x :: T) L := by
  by_cases hxy : x = y
  · rw [hxy]
  · apply mul_left_cancel₀ (sub_ne_zero.mpr hxy)
    rw [newton_identity x y T L]
    linear_combination newton_identity y x T L

/-- The Duhamel convolution depends only on the multiset of costs. -/
private lemma perm_invariant {l₁ l₂ : List ℂ} (h : l₁.Perm l₂) :
    ∀ L : ℂ, exponentialConvolution l₁ L = exponentialConvolution l₂ L := by
  induction h with
  | nil => intro L; rfl
  | @cons x l₁ l₂ hp ih =>
    intro L
    cases l₁ with
    | nil =>
      have hl : l₂ = [] := by
        have h' := hp.symm
        simpa using h'
      subst hl
      rfl
    | cons b T₁ =>
      have hl₂ : l₂ ≠ [] := by
        intro hc
        subst hc
        simp at hp
      obtain ⟨c, T₂, rfl⟩ := List.exists_cons_of_ne_nil hl₂
      have hfun : exponentialConvolution (b :: T₁) = exponentialConvolution (c :: T₂) :=
        funext (fun M => ih M)
      rw [exponentialConvolution_cons_of_ne_nil x (b :: T₁) (List.cons_ne_nil _ _) L,
        exponentialConvolution_cons_of_ne_nil x (c :: T₂) (List.cons_ne_nil _ _) L, hfun]
  | swap x y l => intro L; exact swap_pair y x l L
  | trans _ _ ih₁ ih₂ => intro L; exact (ih₁ L).trans (ih₂ L)

/-- Among `n + 1` distinct positions, two members of the list lie at least `n` apart. -/
private lemma exists_spread {ι : Type} [DecidableEq ι] (pos : ι → ℕ)
    (hpos : Function.Injective pos) (n : ℕ) (l : List ι) (hl : l.Nodup) (hlen : l.length = n + 1) :
    ∃ i ∈ l, ∃ j ∈ l, pos i + n ≤ pos j := by
  have hne : l ≠ [] := by
    rintro rfl
    simp at hlen
  have hTne : l.toFinset.Nonempty := ⟨l.head hne, List.mem_toFinset.mpr (List.head_mem hne)⟩
  have hcard : (l.toFinset.image pos).card = n + 1 := by
    rw [Finset.card_image_of_injective _ hpos, List.toFinset_card_of_nodup hl, hlen]
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image l.toFinset pos hTne
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image l.toFinset pos hTne
  have hsub : l.toFinset.image pos ⊆ Finset.Icc (pos i) (pos j) := by
    intro k hk
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Icc.mpr ⟨hmin m hm, hmax m hm⟩
  have hle := Finset.card_le_card hsub
  rw [hcard, Nat.card_Icc] at hle
  exact ⟨i, List.mem_toFinset.mp hi, j, List.mem_toFinset.mp hj, by omega⟩

/-- Basic facts on the direction of `L` in the cone. -/
private lemma cone_norm_facts (L : ℂ) (hL : 1 ≤ L.re) : 0 < ‖L‖ ∧ L.re / ‖L‖ ≤ 1 := by
  have h1 : L.re ≤ ‖L‖ := le_trans (le_abs_self L.re) (Complex.abs_re_le_norm L)
  have h0 : 0 < ‖L‖ := lt_of_lt_of_le (by linarith) h1
  exact ⟨h0, (div_le_one h0).mpr h1⟩

/-- Real part of a cone-perturbed cost times `L`. -/
private lemma cone_re_lower (L ε : ℂ) (hL : 1 ≤ L.re) (hε : ‖ε‖ ≤ (1 / 8) * (L.re / ‖L‖)) :
    (7 / 8) * L.re ≤ ((1 + ε) * L).re := by
  obtain ⟨h0, _⟩ := cone_norm_facts L hL
  have h0' : ‖L‖ ≠ 0 := h0.ne'
  have hεL : ‖ε‖ * ‖L‖ ≤ (1 / 8) * L.re := by
    have := mul_le_mul_of_nonneg_right hε h0.le
    calc ‖ε‖ * ‖L‖ ≤ (1 / 8) * (L.re / ‖L‖) * ‖L‖ := this
      _ = (1 / 8) * L.re := by field_simp
  have hre : ((1 + ε) * L).re = L.re + (ε * L).re := by
    rw [show (1 + ε) * L = L + ε * L by ring, Complex.add_re]
  have habs : |(ε * L).re| ≤ ‖ε‖ * ‖L‖ := by
    rw [← norm_mul]
    exact Complex.abs_re_le_norm _
  have h2 := (abs_le.mp habs).1
  rw [hre]
  linarith

/-- Norm bounds for a cone-perturbed node `x (1 + ε)`. -/
private lemma cone_node_bounds (x : ℝ) (hx : 0 ≤ x) (ε : ℂ) (hε : ‖ε‖ ≤ 1 / 8) :
    x * (7 / 8) ≤ ‖(x : ℂ) * (1 + ε)‖ ∧ ‖(x : ℂ) * (1 + ε)‖ ≤ x * (9 / 8) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx]
  have h1 : ‖(1 : ℂ) + ε‖ ≤ 1 + ‖ε‖ := by
    have := norm_add_le (1 : ℂ) ε
    rwa [norm_one] at this
  have h2 : 1 - ‖ε‖ ≤ ‖(1 : ℂ) + ε‖ := by
    have := norm_sub_le (1 + ε) ε
    rw [add_sub_cancel_right, norm_one] at this
    linarith
  constructor
  · nlinarith [mul_nonneg hx (sub_nonneg.mpr h2), mul_nonneg hx (sub_nonneg.mpr hε)]
  · nlinarith [mul_nonneg hx (sub_nonneg.mpr h1), mul_nonneg hx (sub_nonneg.mpr hε)]

/-- The case where every cost is at least `a n / 4`: the Hermite-type bound applies directly. -/
private lemma cone_caseB (a : ℝ) (ha : 0 < a) {ι : Type} (ν : ι → ℝ) (ε : ι → ℂ) (n : ℕ)
    (l : List ι) (hlen : l.length = n + 1) (hB : ∀ i ∈ l, a * (n : ℝ) / 4 ≤ ν i)
    (hν : ∀ i ∈ l, 0 ≤ ν i) (L : ℂ) (hL : 1 ≤ L.re) (hs : (5 / a) * Real.log ‖L‖ < L.re)
    (hε : ∀ i ∈ l, ‖ε i‖ ≤ (1 / 8) * (L.re / ‖L‖)) :
    ‖exponentialConvolution (l.map fun j => (ν j : ℂ) * (1 + ε j)) L‖ ≤
      (1 + 13 / a) ^ (n + 1) / (n.factorial : ℝ) := by
  obtain ⟨h0, _⟩ := cone_norm_facts L hL
  have hlog : Real.log ‖L‖ ≤ a * L.re / 5 := by
    have e : (5 / a) * Real.log ‖L‖ * a = 5 * Real.log ‖L‖ := by
      field_simp
    have h' := mul_lt_mul_of_pos_right hs ha
    rw [e] at h'
    linarith
  have hH := exponentialConvolution_norm_le n (l.map fun j => (ν j : ℂ) * (1 + ε j))
    (by simp [hlen]) L (7 / 32 * a * n * L.re) (by
      intro z hz
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
      show 7 / 32 * a * n * L.re ≤ ((ν j : ℂ) * (1 + ε j) * L).re
      rw [show (ν j : ℂ) * (1 + ε j) * L = (ν j : ℂ) * ((1 + ε j) * L) from mul_assoc _ _ _,
        Complex.re_ofReal_mul]
      have hb := cone_re_lower L (ε j) hL (hε j hj)
      calc 7 / 32 * a * n * L.re = (a * (n : ℝ) / 4) * ((7 / 8) * L.re) := by ring
        _ ≤ ν j * ((7 / 8) * L.re) :=
            mul_le_mul_of_nonneg_right (hB j hj) (by linarith)
        _ ≤ ν j * ((1 + ε j) * L).re := mul_le_mul_of_nonneg_left hb (hν j hj))
  have hpow : ‖L‖ ^ n = Real.exp ((n : ℝ) * Real.log ‖L‖) := by
    rw [Real.exp_nat_mul, Real.exp_log h0]
  have hexp_le : ‖L‖ ^ n * Real.exp (-(7 / 32 * a * n * L.re)) ≤ 1 := by
    rw [hpow, ← Real.exp_add, Real.exp_le_one_iff]
    have h1 : (n : ℝ) * Real.log ‖L‖ ≤ (n : ℝ) * (a * L.re / 5) :=
      mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)
    have h2 : 0 ≤ (n : ℝ) * a * L.re :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) ha.le) (by linarith)
    nlinarith
  have hK : 1 ≤ (1 + 13 / a) ^ (n + 1) := by
    apply one_le_pow₀
    have : 0 ≤ 13 / a := by positivity
    linarith
  calc _ ≤ ‖L‖ ^ n * Real.exp (-(7 / 32 * a * n * L.re)) / (n.factorial : ℝ) := hH
    _ ≤ 1 / (n.factorial : ℝ) := div_le_div_of_nonneg_right hexp_le (Nat.cast_nonneg _)
    _ ≤ (1 + 13 / a) ^ (n + 1) / (n.factorial : ℝ) :=
        div_le_div_of_nonneg_right hK (Nat.cast_nonneg _)

/-- The list form of the cone bound. The costs are `ν j (1 + ε j)` for distinct labels `j` in a
list of length `n + 1`; the spacing hypothesis is on the positions `pos j`. -/
private lemma cone_claim (a : ℝ) (ha : 0 < a) {ι : Type} [DecidableEq ι] (pos : ι → ℕ)
    (hpos : Function.Injective pos) (ν : ι → ℝ) (ε : ι → ℂ) (n : ℕ) :
    ∀ (l : List ι), l.Nodup → l.length = n + 1 → (∀ i ∈ l, 0 ≤ ν i) →
      (∀ i ∈ l, ∀ j ∈ l, a * |(pos i : ℝ) - (pos j : ℝ)| ≤ ν i + ν j) →
      ∀ L : ℂ, 1 ≤ L.re → (5 / a) * Real.log ‖L‖ < L.re →
      (∀ i ∈ l, ‖ε i‖ ≤ (1 / 8) * (L.re / ‖L‖)) →
      ‖exponentialConvolution (l.map fun j => (ν j : ℂ) * (1 + ε j)) L‖ ≤
        (1 + 13 / a) ^ (n + 1) / (n.factorial : ℝ) := by
  induction n with
  | zero =>
    intro l _ hlen hν _ L hL hs hε
    by_cases hB : ∀ i ∈ l, a * ((0 : ℕ) : ℝ) / 4 ≤ ν i
    · exact cone_caseB a ha ν ε 0 l hlen hB hν L hL hs hε
    · exfalso
      push Not at hB
      obtain ⟨p, hp, hνp⟩ := hB
      have := hν p hp
      simp at hνp
      linarith
  | succ m ih =>
    intro l hnd hlen hν hpair L hL hs hε
    by_cases hB : ∀ i ∈ l, a * ((m + 1 : ℕ) : ℝ) / 4 ≤ ν i
    · exact cone_caseB a ha ν ε (m + 1) l hlen hB hν L hL hs hε
    push Not at hB
    obtain ⟨p, hp, hνp⟩ := hB
    obtain ⟨i, hi, j, hj, hij⟩ := exists_spread pos hpos (m + 1) l hnd hlen
    have hdist : ((m + 1 : ℕ) : ℝ) ≤ |(pos i : ℝ) - (pos j : ℝ)| := by
      have h' : ((pos i + (m + 1) : ℕ) : ℝ) ≤ ((pos j : ℕ) : ℝ) := by exact_mod_cast hij
      push_cast at h'
      have : (pos j : ℝ) - (pos i : ℝ) ≤ |(pos i : ℝ) - (pos j : ℝ)| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      push_cast at h' ⊢
      linarith
    have hsum : a * ((m + 1 : ℕ) : ℝ) ≤ ν i + ν j :=
      le_trans (mul_le_mul_of_nonneg_left hdist ha.le) (hpair i hi j hj)
    obtain ⟨q, hq, hνq⟩ : ∃ q ∈ l, a * ((m + 1 : ℕ) : ℝ) / 2 ≤ ν q := by
      rcases le_total (ν j) (ν i) with h | h
      · exact ⟨i, hi, by linarith⟩
      · exact ⟨j, hj, by linarith⟩
    have hNpos : 0 < a * ((m + 1 : ℕ) : ℝ) := by positivity
    have hqp : q ≠ p := by
      rintro rfl
      linarith
    -- permutation bookkeeping: move `p` and `q` to the front
    have hq' : q ∈ l.erase p := (List.mem_erase_of_ne hqp).mpr hq
    have h1 : l.Perm (p :: l.erase p) := List.perm_cons_erase hp
    have h2 : (l.erase p).Perm (q :: (l.erase p).erase q) := List.perm_cons_erase hq'
    have h3 : l.Perm (p :: q :: (l.erase p).erase q) := h1.trans (h2.cons p)
    have h4 : l.Perm (q :: p :: (l.erase p).erase q) := h3.trans (List.Perm.swap q p _)
    have h5 : (l.erase q).Perm (p :: (l.erase p).erase q) := by
      have := h4.erase q
      rwa [List.erase_cons_head] at this
    set f : ι → ℂ := fun j => (ν j : ℂ) * (1 + ε j) with hf
    have hE1 : exponentialConvolution (l.map f) L =
        exponentialConvolution (f p :: f q :: ((l.erase p).erase q).map f) L :=
      perm_invariant (h3.map f) L
    have hE2 : exponentialConvolution (f q :: ((l.erase p).erase q).map f) L =
        exponentialConvolution ((l.erase p).map f) L :=
      (perm_invariant (h2.map f) L).symm
    have hE3 : exponentialConvolution (f p :: ((l.erase p).erase q).map f) L =
        exponentialConvolution ((l.erase q).map f) L :=
      (perm_invariant (h5.map f) L).symm
    have hN := newton_identity (f p) (f q) (((l.erase p).erase q).map f) L
    have hkey : (f p - f q) * exponentialConvolution (l.map f) L =
        exponentialConvolution ((l.erase p).map f) L -
          exponentialConvolution ((l.erase q).map f) L := by
      rw [hE1, hN, hE2, hE3]
    obtain ⟨_, hr⟩ := cone_norm_facts L hL
    have hIH1 : ‖exponentialConvolution ((l.erase p).map f) L‖ ≤
        (1 + 13 / a) ^ (m + 1) / (m.factorial : ℝ) :=
      ih (l.erase p) (hnd.erase p) (by have := List.length_erase_of_mem hp; omega)
        (fun i hi => hν i (List.mem_of_mem_erase hi))
        (fun i hi k hk => hpair i (List.mem_of_mem_erase hi) k (List.mem_of_mem_erase hk))
        L hL hs (fun i hi => hε i (List.mem_of_mem_erase hi))
    have hIH2 : ‖exponentialConvolution ((l.erase q).map f) L‖ ≤
        (1 + 13 / a) ^ (m + 1) / (m.factorial : ℝ) :=
      ih (l.erase q) (hnd.erase q) (by have := List.length_erase_of_mem hq; omega)
        (fun i hi => hν i (List.mem_of_mem_erase hi))
        (fun i hi k hk => hpair i (List.mem_of_mem_erase hi) k (List.mem_of_mem_erase hk))
        L hL hs (fun i hi => hε i (List.mem_of_mem_erase hi))
    -- separation of the two costs
    have hεq : ‖ε q‖ ≤ 1 / 8 := by
      have := mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 1 / 8)
      linarith [hε q hq]
    have hεp : ‖ε p‖ ≤ 1 / 8 := by
      have := mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 1 / 8)
      linarith [hε p hp]
    have hfq : ν q * (7 / 8) ≤ ‖f q‖ := (cone_node_bounds (ν q) (hν q hq) (ε q) hεq).1
    have hfp : ‖f p‖ ≤ ν p * (9 / 8) := (cone_node_bounds (ν p) (hν p hp) (ε p) hεp).2
    have hsep : ‖f q‖ - ‖f p‖ ≤ ‖f p - f q‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le (f q) (f p)
    have hdelta : 5 * a * ((m + 1 : ℕ) : ℝ) / 32 ≤ ‖f p - f q‖ := by
      linarith
    -- the Newton bound
    have hXnorm : ‖f p - f q‖ * ‖exponentialConvolution (l.map f) L‖ ≤
        2 * ((1 + 13 / a) ^ (m + 1) / (m.factorial : ℝ)) := by
      calc ‖f p - f q‖ * ‖exponentialConvolution (l.map f) L‖
          = ‖(f p - f q) * exponentialConvolution (l.map f) L‖ := (norm_mul _ _).symm
        _ = ‖exponentialConvolution ((l.erase p).map f) L -
              exponentialConvolution ((l.erase q).map f) L‖ := by rw [hkey]
        _ ≤ ‖exponentialConvolution ((l.erase p).map f) L‖ +
              ‖exponentialConvolution ((l.erase q).map f) L‖ := norm_sub_le _ _
        _ ≤ 2 * ((1 + 13 / a) ^ (m + 1) / (m.factorial : ℝ)) := by linarith
    have hX : 5 * a * ((m + 1 : ℕ) : ℝ) / 32 * ‖exponentialConvolution (l.map f) L‖ ≤
        2 * ((1 + 13 / a) ^ (m + 1) / (m.factorial : ℝ)) :=
      le_trans (mul_le_mul_of_nonneg_right hdelta (norm_nonneg _)) hXnorm
    -- clear denominators and conclude
    have hF : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    have hK1 : 1 ≤ 1 + 13 / a := by
      have : 0 ≤ 13 / a := by positivity
      linarith
    have hcoef : (5 * a / 32) * (1 + 13 / a) = 5 * a / 32 + 65 / 32 := by
      field_simp
      ring
    have hK2 : 2 ≤ (5 * a / 32) * (1 + 13 / a) := by
      rw [hcoef]
      linarith
    have hKp : 0 ≤ (1 + 13 / a) ^ (m + 1) := by positivity
    have hXF : 5 * a * ((m + 1 : ℕ) : ℝ) / 32 * ‖exponentialConvolution (l.map f) L‖ *
        (m.factorial : ℝ) ≤ 2 * (1 + 13 / a) ^ (m + 1) := by
      have h := mul_le_mul_of_nonneg_right hX hF.le
      have e : 2 * ((1 + 13 / a) ^ (m + 1) / (m.factorial : ℝ)) * (m.factorial : ℝ) =
          2 * (1 + 13 / a) ^ (m + 1) := by
        field_simp
      linarith [h, e]
    rw [Nat.factorial_succ, Nat.cast_mul, le_div_iff₀ (by positivity)]
    have hXX : ‖exponentialConvolution (l.map f) L‖ * (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) *
        (5 * a / 32) ≤ (1 + 13 / a) ^ (m + 1 + 1) * (5 * a / 32) := by
      have hpow : (1 + 13 / a) ^ (m + 1 + 1) = (1 + 13 / a) * (1 + 13 / a) ^ (m + 1) := by ring
      rw [hpow]
      push_cast at hXF ⊢
      nlinarith [hXF, hK2, hKp, mul_le_mul_of_nonneg_right hK2 hKp]
    exact le_of_mul_le_mul_right hXX (by positivity)

/- Proof sketch (larger; `lem:mixed-tree`, `08-mixed.tex:388–420`). Write `C_j := ν_j (1 + ε_j)`, `ρ := Re L / ‖L‖`. The sorted
values satisfy: the `l`-th smallest `ν` is `≥ a (l - 1)/2` (if `l` values are `≤ t`, their indices span `≥ l - 1`, so
`2t ≥ a (l - 1)` by the pair bound); at most one `ν_j` is `0`. Represent the convolution as a circle integral
(`exponentialConvolution_eq_circle`) and deform: the residue at the zero pole (if any) is `∏_{j ≠ j₀} (-C_j)^{-1}`, of modulus
`≤ ∏ 2/ν_j ≤ (4/a)^r / r!` (sorted bound); the rest of the circle is deformed to the rays `arg z = ±2κρ` (indented at `0`) and
closed at infinity (the integrand decays like `e^{-Re (zL)}`, `Re (zL) ≥ x |L| cos (arg z + arg L)`, and on the rays
`Re (zL) ≥ x Re L / 2` because `|arg L| = arccos ρ` and the ray angle `2κρ ≤ ρ/2` keeps `cos` above `ρ/2` — choose `κ ≤ 1/8`).
On a ray at modulus `x`, all `C_j` lie within angle `κρ` of the positive real axis, so `|z - C_j| ≥ sin (κρ) |C_j| ≥ (κρ/2) ν_j`
for every `j`, and `|z - C_j| ≥ |ν_j - x|/2` too; the indices with `ν_j ≤ 2x + 2` are at most `K(x+1)` many, the others have
`|z - C_j| ≥ ν_j/4 ≥ a (l-1)/8` in sorted order; hence `r! ∏_j |z - C_j|^{-1} ≤ K_*^{r+1} (K_*/ρ)^{K_*(x+1)}` (the factorial of
the initial `m ≤ K(x+1)` indices is `≤ K^m x^m`). Integrate: `∫_0^∞ e^{-x Re L/2} (K_*/ρ)^{K_*(x+1)} dx ≤ 4 (K_*/ρ)^{K_*} / Re L`
once `Re L ≥ 4 K_* log (K_*/ρ)`; with `log (1/ρ) = log ‖L‖ - log Re L ≤ Re L / s` this holds for `s ≥ 8 K_*` and `Re L ≥ T₁`
large, and then `(K_*/ρ)^{K_*} / Re L ≤ e^{K_* log K_* + Re L/8}/Re L`… absorb: take the factor `e^{-x Re L/4}` from half the decay
for the `(1/ρ)^{K_* x}` part and bound `(1/ρ)^{K_*} ≤ e^{K_* Re L / s} ≤ e^{Re L/8}` against the leftover `e^{-Re L/8}`-type gain from
the cap at `x ≥ 1/2`; for `x ≤ 1/2` only boundedly many indices have `ν_j ≤ 3`, so a fixed power of `1/ρ` appears and is paid by
`Re L ≥ s log ‖L‖` as above. -/
/-- Exponential convolutions with nearly real costs of sorted growth are bounded by `K^{r+1}/r!` on a polylogarithmic
sector, uniformly. -/
theorem exists_convolution_cone_bound (a : ℝ) (ha : 0 < a) :
    ∃ K s κ T₁ : ℝ, 1 ≤ K ∧ 0 < s ∧ 0 < κ ∧ ∀ (r : ℕ) (ν : Fin (r + 1) → ℝ) (ε : Fin (r + 1) → ℂ) (L : ℂ),
      (∀ j, 0 ≤ ν j) → (∀ j j' : Fin (r + 1), a * |(j : ℝ) - (j' : ℝ)| ≤ ν j + ν j') →
      (∀ j, ‖ε j‖ ≤ κ * (L.re / ‖L‖)) → T₁ ≤ L.re → s * Real.log ‖L‖ < L.re →
      ‖exponentialConvolution (List.ofFn fun j => (ν j : ℂ) * (1 + ε j)) L‖ ≤
        K ^ (r + 1) / (r.factorial : ℝ) := by
  refine ⟨1 + 13 / a, 5 / a, 1 / 8, 1, ?_, by positivity, by norm_num, ?_⟩
  · have : 0 ≤ 13 / a := by positivity
    linarith
  · intro r ν ε L hν hpair hε hT hs
    have hc := cone_claim a ha Fin.val Fin.val_injective ν ε r
      (List.finRange (r + 1)) (List.nodup_finRange _) List.length_finRange
      (fun i _ => hν i) (fun i _ j _ => hpair i j) L hT hs (fun i _ => hε i)
    rw [List.ofFn_eq_map]
    exact hc

end Hilbert16.MixedLayers
