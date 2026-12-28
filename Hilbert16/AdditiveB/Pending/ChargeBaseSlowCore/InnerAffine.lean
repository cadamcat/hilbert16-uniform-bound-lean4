import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Links
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.Blueprint.Controls
/-! # Affine images of inner factors -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom SlowChargeInner SlowChargeInnerLink SlowChargeOuter SlowChargeOuterLink
  chargeArguments chargeFringeTerm chargePrefactor)
open scoped BigOperators

/-- An affine image `c * (f - b)` of a function analytic on `s` is analytic on `s`. -/
private theorem analyticOnNhd_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s : Set E} {f : E → ℂ} (hf : AnalyticOnNhd ℂ f s) (b c : ℂ) :
    AnalyticOnNhd ℂ (fun p => c * (f p - b)) s :=
  (analyticOnNhd_const (v := c)).mul (hf.sub analyticOnNhd_const)

/-- The derivatives of `z ↦ c * (F z - κ)`: the constant `κ` contributes only to the zeroth
derivative. -/
private theorem iteratedDeriv_affine (F : ℂ → ℂ) (c κ : ℂ) (n : ℕ) (x : ℂ) :
    iteratedDeriv n (fun z => c * (F z - κ)) x =
      c * iteratedDeriv n F x - (if n = 0 then c * κ else 0) := by
  cases n with
  | zero => simp [mul_sub]
  | succ n =>
    have h1 : deriv (fun z => c * (F z - κ)) = fun z => c * deriv F z := by
      rw [deriv_const_mul_field', deriv_sub_const_fun]
    rw [iteratedDeriv_succ', iteratedDeriv_succ', h1, iteratedDeriv_const_mul_field]
    simp

/-- Sum of the order-`k` terms `(if k = 0 then b else 0) * x ^ k` over `range J`. -/
private theorem sum_shift_range (b x : ℂ) (J : ℕ) :
    ∑ k ∈ Finset.range J, (if k = 0 then b else 0) * x ^ k = if J = 0 then 0 else b := by
  cases J with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    simp

/-- For `J ≠ 0`, the shifted coefficient sum equals the unshifted sum minus `c * b`. -/
private theorem sum_shifted_formal (b c : ℂ) (F : ℕ → ℂ) (q : ℂ) (J : ℕ) (hJ : J ≠ 0) :
    ∑ k ∈ Finset.range J, c * (F k - (if k = 0 then b else 0)) * q⁻¹ ^ k
      = c * (∑ k ∈ Finset.range J, F k * q⁻¹ ^ k) - c * b := by
  have hs := sum_shift_range b q⁻¹ J
  rw [if_neg hJ] at hs
  calc ∑ k ∈ Finset.range J, c * (F k - (if k = 0 then b else 0)) * q⁻¹ ^ k
      = ∑ k ∈ Finset.range J, (c * (F k * q⁻¹ ^ k) - c * ((if k = 0 then b else 0) * q⁻¹ ^ k)) :=
        Finset.sum_congr rfl fun k _ => by ring
    _ = c * (∑ k ∈ Finset.range J, F k * q⁻¹ ^ k)
          - c * (∑ k ∈ Finset.range J, (if k = 0 then b else 0) * q⁻¹ ^ k) := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = c * (∑ k ∈ Finset.range J, F k * q⁻¹ ^ k) - c * b := by rw [hs]

/-- Growth bound: `K g^(k+1) ≤ ((K+1)(g+B+1))^(k+1)` for `K, B ≥ 0` and `g ≥ 1`. -/
private theorem gevrey_pow_le_affine (K g B : ℝ) (k : ℕ) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hg : 1 ≤ g) : K * g ^ (k + 1) ≤ ((K + 1) * (g + B + 1)) ^ (k + 1) := by
  have hS : 0 ≤ g + B + 1 := by linarith
  have hgG : g ≤ (K + 1) * (g + B + 1) := by nlinarith [mul_nonneg hK hS]
  have hKg : K * g ≤ (K + 1) * (g + B + 1) := by nlinarith [mul_nonneg hK hS, mul_nonneg hK hB]
  have hG0 : 0 ≤ (K + 1) * (g + B + 1) := mul_nonneg (by linarith) hS
  have hpow : g ^ k ≤ ((K + 1) * (g + B + 1)) ^ k := pow_le_pow_left₀ (by linarith) hgG k
  calc K * g ^ (k + 1) = (K * g) * g ^ k := by ring
    _ ≤ ((K + 1) * (g + B + 1)) * ((K + 1) * (g + B + 1)) ^ k :=
        mul_le_mul hKg hpow (pow_nonneg (by linarith) k) hG0
    _ = ((K + 1) * (g + B + 1)) ^ (k + 1) := by ring

/-- Points of the inner room have positive norm, since their real part exceeds the threshold. -/
private theorem norm_pos_of_mem_additiveInnerRoom {θ₀ α₀ : ℝ} {upper : Bool} (hθ₀ : 1 ≤ θ₀)
    {q : ℂ} (hq : q ∈ additiveInnerRoom θ₀ α₀ upper) : 0 < ‖q‖ := by
  have h1 : θ₀ < q.re := hq.1
  have h2 : q.re ≤ ‖q‖ := Complex.re_le_norm q
  linarith

/-- An affine image `c • (I - b)` of an inner factor is an inner factor, linked to the affine image of the linked quantity.
Proof sketch: `inner' := c (inner - b)`, `innerFormal' k := c (innerFormal k - [k = 0] b)`, `innerInfinite' α := c (innerInfinite α - [α = 0] b)`,
`gevrey' := (‖c‖ + 1) (gevrey + ‖b‖ + 1)`; every field by linearity (analyticity: `AnalyticOnNhd.sub`, `.const_mul`; bounds by the
triangle inequality and `1 ≤ gevrey'`; formal/infinite expansions: the sums commute with the affine map since the `b` term only affects
the order-`0` coefficient, which is in every truncation with `J ≥ 1`; for `J = 0` the window forces `‖q‖ = 0`, impossible on the inner
room). Link: `‖c (f - b) - c (inner - b)‖ = ‖c‖ ‖f - inner‖`. Source: `06-additive.tex:1162–1196`. -/
theorem SlowChargeInner.exists_affine {a : ℕ} {d : ℕ} {r θ₀ s₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (hθ₀ : 1 ≤ θ₀) (I : Hilbert16.AdditiveA.SlowChargeInner d r θ₀ α₀ room upper)
    {f : ℝ → ℂ → ℂ → ComplexSpace a → ℂ} (hf : Hilbert16.AdditiveA.SlowChargeInnerLink s₀ I f) (b c : ℂ) :
    ∃ I' : Hilbert16.AdditiveA.SlowChargeInner d r θ₀ α₀ room upper,
      (∀ R q z w, I'.inner R q z w = c * (I.inner R q z w - b)) ∧
      I'.formalRadius = I.formalRadius ∧
      (∀ z w, I'.innerFormal 0 z w = c * (I.innerFormal 0 z w - b)) ∧
      (∀ q w, I'.innerInfinite 0 q w = c * (I.innerInfinite 0 q w - b)) ∧
      Hilbert16.AdditiveA.SlowChargeInnerLink s₀ I' (fun R q Q w => c * (f R q Q w - b)) := by
  refine ⟨{
      inner := fun R q z w => c * (I.inner R q z w - b)
      innerFormal := fun k z w => c * (I.innerFormal k z w - (if k = 0 then b else 0))
      innerInfinite := fun α q w => c * (I.innerInfinite α q w - (if α = 0 then b else 0))
      formalRadius := I.formalRadius
      formalRadius_gt := I.formalRadius_gt
      gevrey := (‖c‖ + 1) * (I.gevrey + ‖b‖ + 1)
      one_le_gevrey := one_le_mul_of_one_le_of_one_le (by linarith [norm_nonneg c])
          (by linarith [norm_nonneg b, I.one_le_gevrey])
      inner_analytic := fun R => analyticOnNhd_affine (I.inner_analytic R) b c
      inner_bound := by
          intro R q z w hq hqR hz hw hzR
          have h := I.inner_bound R q z w hq hqR hz hw hzR
          calc ‖c * (I.inner R q z w - b)‖ = ‖c‖ * ‖I.inner R q z w - b‖ := norm_mul _ _
            _ ≤ ‖c‖ * (‖I.inner R q z w‖ + ‖b‖) :=
                mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
            _ ≤ ‖c‖ * (I.gevrey + ‖b‖) :=
                mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
            _ ≤ (‖c‖ + 1) * (I.gevrey + ‖b‖ + 1) := by
                nlinarith [norm_nonneg c, norm_nonneg b, I.one_le_gevrey]
      inner_anchor := by
          obtain ⟨c0, A, P, h0, hA, hP, hbd⟩ := I.inner_anchor
          refine ⟨c0, (‖c‖ + 1) * A, P, h0, mul_pos (by positivity) hA, hP, ?_⟩
          intro R R' q z w h1 h2 h3 hq hq2 hz hw hzR
          have e : c * (I.inner R q z w - b) - c * (I.inner R' q z w - b)
              = c * (I.inner R q z w - I.inner R' q z w) := by ring
          have hb := hbd R R' q z w h1 h2 h3 hq hq2 hz hw hzR
          have hn := norm_nonneg (I.inner R q z w - I.inner R' q z w)
          calc ‖c * (I.inner R q z w - b) - c * (I.inner R' q z w - b)‖
              = ‖c‖ * ‖I.inner R q z w - I.inner R' q z w‖ := by rw [e, norm_mul]
            _ ≤ (‖c‖ + 1) * ‖I.inner R q z w - I.inner R' q z w‖ :=
                mul_le_mul_of_nonneg_right (by linarith [norm_nonneg c]) hn
            _ ≤ (‖c‖ + 1) * (A * (1 + R) ^ P * Real.exp (-c0 * R)) :=
                mul_le_mul_of_nonneg_left hb (by positivity)
            _ = (‖c‖ + 1) * A * (1 + R) ^ P * Real.exp (-c0 * R) := by ring
      innerFormal_analytic := fun k =>
          analyticOnNhd_affine (I.innerFormal_analytic k) (if k = 0 then b else 0) c
      innerFormal_bound := by
          intro k z w hz hw
          have hF := I.innerFormal_bound k z w hz hw
          by_cases hk : k = 0
          · subst hk
            have hF0 : ‖I.innerFormal 0 z w‖ ≤ I.gevrey := by simpa using hF
            have hb : ‖I.innerFormal 0 z w - b‖ ≤ I.gevrey + ‖b‖ :=
              le_trans (norm_sub_le _ _) (by linarith)
            calc ‖c * (I.innerFormal 0 z w - (if (0 : ℕ) = 0 then b else 0))‖
                = ‖c‖ * ‖I.innerFormal 0 z w - b‖ := by rw [if_pos rfl, norm_mul]
              _ ≤ ‖c‖ * (I.gevrey + ‖b‖) := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
              _ ≤ ((‖c‖ + 1) * (I.gevrey + ‖b‖ + 1)) ^ (0 + 1) * ((Nat.factorial 0 : ℕ) : ℝ) := by
                  simp only [zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, mul_one]
                  nlinarith [norm_nonneg c, norm_nonneg b, I.one_le_gevrey]
          · have hpow := gevrey_pow_le_affine ‖c‖ I.gevrey ‖b‖ k (norm_nonneg c)
              (norm_nonneg b) I.one_le_gevrey
            calc ‖c * (I.innerFormal k z w - (if k = 0 then b else 0))‖
                = ‖c‖ * ‖I.innerFormal k z w‖ := by rw [if_neg hk, sub_zero, norm_mul]
              _ ≤ ‖c‖ * (I.gevrey ^ (k + 1) * (k.factorial : ℝ)) :=
                  mul_le_mul_of_nonneg_left hF (norm_nonneg _)
              _ = (‖c‖ * I.gevrey ^ (k + 1)) * (k.factorial : ℝ) := by ring
              _ ≤ ((‖c‖ + 1) * (I.gevrey + ‖b‖ + 1)) ^ (k + 1) * (k.factorial : ℝ) :=
                  mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)
      inner_formal := by
          try dsimp only
          obtain ⟨p₀, hp₀, hI⟩ := I.inner_formal
          refine ⟨p₀, hp₀, fun p hp hpp => ?_⟩
          obtain ⟨decay, constant, hdec, hconst, hb⟩ := hI p hp hpp
          refine ⟨decay, (‖c‖ + 1) * constant, hdec, mul_pos (by positivity) hconst, ?_⟩
          intro R q z w hq hqR hz hw hzR J hJ1 hJ2
          have hq0 := norm_pos_of_mem_additiveInnerRoom hθ₀ hq
          rcases Nat.eq_zero_or_pos J with hJ0 | hJpos
          · exfalso
            subst hJ0
            have : 0 < p * ‖q‖ := mul_pos hp hq0
            simp only [Nat.cast_zero, mul_zero] at hJ1
            linarith
          · have hJne : J ≠ 0 := Nat.pos_iff_ne_zero.mp hJpos
            have hsum : ∑ k ∈ Finset.range J, c * (I.innerFormal k z w - (if k = 0 then b else 0)) * q⁻¹ ^ k
                = c * (∑ k ∈ Finset.range J, I.innerFormal k z w * q⁻¹ ^ k) - c * b :=
              sum_shifted_formal b c (fun k => I.innerFormal k z w) q J hJne
            have hI' := hb R q z w hq hqR hz hw hzR J hJ1 hJ2
            have e : c * (I.inner R q z w - b)
                - (c * (∑ k ∈ Finset.range J, I.innerFormal k z w * q⁻¹ ^ k) - c * b)
                = c * (I.inner R q z w - ∑ k ∈ Finset.range J, I.innerFormal k z w * q⁻¹ ^ k) := by
              ring
            have hE : 0 ≤ constant * Real.exp (-(decay * ‖q‖)) :=
              mul_nonneg hconst.le (Real.exp_pos _).le
            rw [hsum, e, norm_mul]
            calc ‖c‖ * ‖I.inner R q z w - ∑ k ∈ Finset.range J, I.innerFormal k z w * q⁻¹ ^ k‖
                ≤ ‖c‖ * (constant * Real.exp (-(decay * ‖q‖))) :=
                  mul_le_mul_of_nonneg_left hI' (norm_nonneg _)
              _ ≤ (‖c‖ + 1) * (constant * Real.exp (-(decay * ‖q‖))) :=
                  mul_le_mul_of_nonneg_right (by linarith [norm_nonneg c]) hE
              _ = (‖c‖ + 1) * constant * Real.exp (-(decay * ‖q‖)) := by ring
      innerInfinite_analytic := fun α =>
          analyticOnNhd_affine (I.innerInfinite_analytic α) (if α = 0 then b else 0) c
      innerInfinite_bound := by
          intro α
          obtain ⟨C0, hC0⟩ := I.innerInfinite_bound α
          refine ⟨‖c‖ * (|C0| + ‖(if α = 0 then b else 0)‖), fun q w hq hw => ?_⟩
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          calc ‖I.innerInfinite α q w - (if α = 0 then b else 0)‖
              ≤ ‖I.innerInfinite α q w‖ + ‖(if α = 0 then b else 0)‖ := norm_sub_le _ _
            _ ≤ |C0| + ‖(if α = 0 then b else 0)‖ := by
                linarith [hC0 q w hq hw, le_abs_self C0]
      inner_infinite := by
          try dsimp only
          intro N
          obtain ⟨C0, hC0pos, hC0⟩ := I.inner_infinite N
          refine ⟨(‖c‖ + 1) * (C0 + ‖b‖), mul_pos (by positivity) (by linarith [norm_nonneg b]), ?_⟩
          intro R q z w hq hqR hz hw hzR
          have hR : 0 < R := by linarith [norm_nonneg q]
          have hRinv : 0 ≤ R⁻¹ := inv_nonneg.mpr hR.le
          have hT : 0 ≤ ‖z‖ ^ N + R⁻¹ ^ N :=
            add_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg hRinv _)
          have hs : ∑ α ∈ Finset.range N, c * (I.innerInfinite α q w - (if α = 0 then b else 0)) * z ^ α
              = c * (∑ α ∈ Finset.range N, I.innerInfinite α q w * z ^ α)
                - c * (if N = 0 then 0 else b) := by
            rw [← sum_shift_range b z N, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun α _ => by ring
          rw [hs]
          have e : c * (I.inner R q z w - b)
              - (c * (∑ α ∈ Finset.range N, I.innerInfinite α q w * z ^ α)
                - c * (if N = 0 then 0 else b))
              = c * (I.inner R q z w - ∑ α ∈ Finset.range N, I.innerInfinite α q w * z ^ α)
                + c * ((if N = 0 then 0 else b) - b) := by ring
          rw [e]
          have h1 : ‖c * (I.inner R q z w - ∑ α ∈ Finset.range N, I.innerInfinite α q w * z ^ α)‖
              ≤ ‖c‖ * (C0 * (‖z‖ ^ N + R⁻¹ ^ N)) := by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hC0 R q z w hq hqR hz hw hzR) (norm_nonneg _)
          have h2 : ‖c * ((if N = 0 then 0 else b) - b)‖ ≤ ‖c‖ * (‖b‖ * (‖z‖ ^ N + R⁻¹ ^ N)) := by
            rw [norm_mul]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            by_cases hN : N = 0
            · subst hN
              norm_num <;> linarith [norm_nonneg b]
            · rw [if_neg hN, sub_self, norm_zero]
              exact mul_nonneg (norm_nonneg _) hT
          calc _ ≤ ‖c * (I.inner R q z w - ∑ α ∈ Finset.range N, I.innerInfinite α q w * z ^ α)‖
                + ‖c * ((if N = 0 then 0 else b) - b)‖ := norm_add_le _ _
            _ ≤ ‖c‖ * (C0 * (‖z‖ ^ N + R⁻¹ ^ N)) + ‖c‖ * (‖b‖ * (‖z‖ ^ N + R⁻¹ ^ N)) :=
                add_le_add h1 h2
            _ = ‖c‖ * (C0 + ‖b‖) * (‖z‖ ^ N + R⁻¹ ^ N) := by ring
            _ ≤ (‖c‖ + 1) * (C0 + ‖b‖) * (‖z‖ ^ N + R⁻¹ ^ N) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (by linarith [norm_nonneg c]) (by linarith [norm_nonneg b])) hT
      infinite_formal := by
          try dsimp only
          intro α
          obtain ⟨p₀, hp₀, hI⟩ := I.infinite_formal α
          refine ⟨p₀, hp₀, fun p hp hpp => ?_⟩
          obtain ⟨decay, constant, hdec, hconst, hb⟩ := hI p hp hpp
          refine ⟨decay, (‖c‖ + 1) * constant, hdec, mul_pos (by positivity) hconst, ?_⟩
          intro q w hq hw J hJ1 hJ2
          have hq0 := norm_pos_of_mem_additiveInnerRoom hθ₀ hq
          rcases Nat.eq_zero_or_pos J with hJ0 | hJpos
          · exfalso
            subst hJ0
            have : 0 < p * ‖q‖ := mul_pos hp hq0
            simp only [Nat.cast_zero, mul_zero] at hJ1
            linarith
          · have hJne : J ≠ 0 := Nat.pos_iff_ne_zero.mp hJpos
            have hI' := hb q w hq hw J hJ1 hJ2
            have hE : 0 ≤ constant * Real.exp (-(decay * ‖q‖)) :=
              mul_nonneg hconst.le (Real.exp_pos _).le
            by_cases hα : α = 0
            · subst hα
              simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one,
                if_true, eq_self_iff_true] at hI' ⊢
              have hsum : ∑ k ∈ Finset.range J, c * (I.innerFormal k 0 w - (if k = 0 then b else 0)) * q⁻¹ ^ k
                  = c * (∑ k ∈ Finset.range J, I.innerFormal k 0 w * q⁻¹ ^ k) - c * b :=
                sum_shifted_formal b c (fun k => I.innerFormal k 0 w) q J hJne
              have e : c * (I.innerInfinite 0 q w - b)
                  - (c * (∑ k ∈ Finset.range J, I.innerFormal k 0 w * q⁻¹ ^ k) - c * b)
                  = c * (I.innerInfinite 0 q w - ∑ k ∈ Finset.range J, I.innerFormal k 0 w * q⁻¹ ^ k) := by
                ring
              rw [hsum, e, norm_mul]
              calc ‖c‖ * ‖I.innerInfinite 0 q w - ∑ k ∈ Finset.range J, I.innerFormal k 0 w * q⁻¹ ^ k‖
                  ≤ ‖c‖ * (constant * Real.exp (-(decay * ‖q‖))) :=
                    mul_le_mul_of_nonneg_left hI' (norm_nonneg _)
                _ ≤ (‖c‖ + 1) * (constant * Real.exp (-(decay * ‖q‖))) :=
                    mul_le_mul_of_nonneg_right (by linarith [norm_nonneg c]) hE
                _ = (‖c‖ + 1) * constant * Real.exp (-(decay * ‖q‖)) := by ring
            · have hterm : ∀ k : ℕ,
                  iteratedDeriv α (fun z => c * (I.innerFormal k z w - (if k = 0 then b else 0))) 0
                      / (α.factorial : ℂ) * q⁻¹ ^ k
                  = c * (iteratedDeriv α (fun z => I.innerFormal k z w) 0 / (α.factorial : ℂ)
                      * q⁻¹ ^ k) := by
                intro k
                rw [iteratedDeriv_affine, if_neg hα, sub_zero]
                ring
              simp only [hterm]
              rw [← Finset.mul_sum, if_neg hα, sub_zero, ← mul_sub, norm_mul]
              calc ‖c‖ * ‖I.innerInfinite α q w
                    - ∑ k ∈ Finset.range J,
                      (iteratedDeriv α (fun z => I.innerFormal k z w) 0 / (α.factorial : ℂ)) * q⁻¹ ^ k‖
                  ≤ ‖c‖ * (constant * Real.exp (-(decay * ‖q‖))) :=
                    mul_le_mul_of_nonneg_left hI' (norm_nonneg _)
                _ ≤ (‖c‖ + 1) * (constant * Real.exp (-(decay * ‖q‖))) :=
                    mul_le_mul_of_nonneg_right (by linarith [norm_nonneg c]) hE
                _ = (‖c‖ + 1) * constant * Real.exp (-(decay * ‖q‖)) := by ring
    }, fun _ _ _ _ => rfl,
      rfl, fun z w => by simp, fun q w => by simp, ?_⟩
  obtain ⟨T, decay, constant, hdec, hconst, hbd⟩ := hf
  refine ⟨T, decay, (‖c‖ + 1) * constant, hdec, mul_pos (by positivity) hconst, ?_⟩
  intro q Q hQ hT w hw R hR1 hR2 hqR
  have hI := hbd q Q hQ hT w hw R hR1 hR2 hqR
  have hE : 0 ≤ constant * Real.exp (-(decay * ‖Q‖)) :=
    mul_nonneg hconst.le (Real.exp_pos _).le
  have e : c * (f R q Q w - b) - c * (I.inner R q (chargeArguments d q Q 0) w - b)
      = c * (f R q Q w - I.inner R q (chargeArguments d q Q 0) w) := by ring
  show ‖c * (f R q Q w - b) - c * (I.inner R q (chargeArguments d q Q 0) w - b)‖
      ≤ (‖c‖ + 1) * constant * Real.exp (-(decay * ‖Q‖))
  rw [e, norm_mul]
  calc ‖c‖ * ‖f R q Q w - I.inner R q (chargeArguments d q Q 0) w‖
      ≤ ‖c‖ * (constant * Real.exp (-(decay * ‖Q‖))) :=
        mul_le_mul_of_nonneg_left hI (norm_nonneg _)
    _ ≤ (‖c‖ + 1) * (constant * Real.exp (-(decay * ‖Q‖))) :=
        mul_le_mul_of_nonneg_right (by linarith [norm_nonneg c]) hE
    _ = (‖c‖ + 1) * constant * Real.exp (-(decay * ‖Q‖)) := by ring

end Hilbert16.AdditiveB
