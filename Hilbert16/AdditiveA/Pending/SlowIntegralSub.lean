import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveA.Pending.SlowIntegral
import Hilbert16.AdditiveA.Pending.SlowIntegralSum
/-! # Integrals of sums of slow profiles over a subsegment -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set

/- Proof sketch. Put `d = t₁ - t₀ ≥ 0`, `a' = a + t₀ b > 0`, `b' = d b ≥ 0` (so
`a' + b' = a + t₁ b ≤ a + b ≤ 2B`), `σ t = t₀ + t d ∈ [0,1]` for `t ∈ [0,1]`,
`g' = g ∘ σ`, `φ' = φ ∘ σ`, `h' t = d • h (σ t)` (`HasDerivAt.scomp` with the affine map).
Then `a' + t b' = a + σ t b`, so `hg` transfers; `g' t > 0` from the lower bound.
For `e j < 0`: `(a / g)^(-e j) ≤ (a' / g)^(-e j)` (`Real.rpow_le_rpow`, `a ≤ a'`).
So `‖h' t‖ = d ‖h (σ t)‖ ≤ M Σ (…) (d b) / g' t` (`Finset.mul_sum`). Apply
`slow_integral_sum_le` to `φ'`; `φ' 1 - φ' 0 = φ t₁ - φ t₀`. -/
/-- The variation over a subsegment of a function whose derivative is bounded
by a sum of slow profile powers along a segment of moduli is bounded by the
sum of the constants of the exponents. Source: `06-additive.tex:146–158`. -/
theorem slow_integral_sum_sub_le {a b B : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hB : a + b ≤ 2 * B)
    {s : ℕ} {e : Fin s → ℝ} (he : ∀ j, e j ≠ 0) {g : ℝ → ℝ}
    (hg : ∀ τ ∈ Icc (0 : ℝ) 1, (a + τ * b) / 5 ≤ g τ ∧ g τ ≤ 2 * (a + τ * b))
    {φ h : ℝ → ℂ} (hφ : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt φ (h τ) τ) {M : ℝ} (hM : 0 ≤ M)
    (hh : ∀ τ ∈ Icc (0 : ℝ) 1, ‖h τ‖ ≤
      M * ∑ j, (if e j < 0 then (a / g τ) ^ (-e j) else (g τ / B) ^ e j) * b / g τ)
    {t₀ t₁ : ℝ} (h₀ : 0 ≤ t₀) (h₀₁ : t₀ ≤ t₁) (h₁ : t₁ ≤ 1) :
    ‖φ t₁ - φ t₀‖ ≤ M * ∑ j, slowIntegralConstant (e j) := by
  let d : ℝ := t₁ - t₀
  let σ : ℝ → ℝ := fun τ => t₀ + τ * d
  let a' : ℝ := a + t₀ * b
  let b' : ℝ := d * b
  let g' : ℝ → ℝ := fun τ => g (σ τ)
  let φ' : ℝ → ℂ := fun τ => φ (σ τ)
  let h' : ℝ → ℂ := fun τ => d • h (σ τ)
  have hd : 0 ≤ d := by
    dsimp [d]
    linarith
  have ha' : 0 < a' := by
    dsimp [a']
    exact lt_of_lt_of_le ha (le_add_of_nonneg_right (mul_nonneg h₀ hb))
  have hb' : 0 ≤ b' := mul_nonneg hd hb
  have haa' : a ≤ a' := by
    dsimp [a']
    exact le_add_of_nonneg_right (mul_nonneg h₀ hb)
  have hab' : a' + b' = a + t₁ * b := by
    dsimp [a', b', d]
    ring
  have ht₁b : t₁ * b ≤ b := by
    calc
      t₁ * b ≤ 1 * b := mul_le_mul_of_nonneg_right h₁ hb
      _ = b := by ring
  have hB' : a' + b' ≤ 2 * B := by
    rw [hab']
    linarith
  have hσmem : ∀ τ ∈ Icc (0 : ℝ) 1, σ τ ∈ Icc (0 : ℝ) 1 := by
    intro τ hτ
    have hτd : τ * d ≤ d := by
      calc
        τ * d ≤ 1 * d := mul_le_mul_of_nonneg_right hτ.2 hd
        _ = d := by ring
    constructor
    · dsimp [σ]
      exact add_nonneg h₀ (mul_nonneg hτ.1 hd)
    · dsimp [σ]
      calc
        t₀ + τ * d ≤ t₀ + d := by simpa [add_comm] using (add_le_add_left hτd t₀)
        _ = t₁ := by dsimp [d]; ring
        _ ≤ 1 := h₁
  have hlin : ∀ τ, a' + τ * b' = a + σ τ * b := by
    intro τ
    dsimp [a', b', σ, d]
    ring
  have hg' : ∀ τ ∈ Icc (0 : ℝ) 1,
      (a' + τ * b') / 5 ≤ g' τ ∧ g' τ ≤ 2 * (a' + τ * b') := by
    intro τ hτ
    have h := hg (σ τ) (hσmem τ hτ)
    simpa [g', hlin τ] using h
  have hφ' : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt φ' (h' τ) τ := by
    intro τ hτ
    have hσderiv : HasDerivAt σ d τ := by
      have hmul : HasDerivAt (fun x : ℝ => x * d) d τ := by
        simpa using (hasDerivAt_id τ).mul_const d
      simpa [σ] using hmul.const_add t₀
    have hcomp := HasDerivAt.scomp τ (hφ (σ τ) (hσmem τ hτ)) hσderiv
    simpa [φ', h', Function.comp_def] using hcomp
  have hh' : ∀ τ ∈ Icc (0 : ℝ) 1, ‖h' τ‖ ≤
      M * ∑ j, (if e j < 0 then (a' / g' τ) ^ (-e j) else (g' τ / B) ^ e j) * b' / g' τ := by
    intro τ hτ
    have hστ := hσmem τ hτ
    have hgg := hg (σ τ) hστ
    have haσ : 0 < a + σ τ * b := by
      exact lt_of_lt_of_le ha (le_add_of_nonneg_right (mul_nonneg hστ.1 hb))
    have hgpos : 0 < g (σ τ) := by
      have hlower : 0 < (a + σ τ * b) / 5 := div_pos haσ (by norm_num)
      exact lt_of_lt_of_le hlower hgg.1
    have hsum :
        ∑ j, (if e j < 0 then (a / g' τ) ^ (-e j) else (g' τ / B) ^ e j) * b' / g' τ ≤
        ∑ j, (if e j < 0 then (a' / g' τ) ^ (-e j) else (g' τ / B) ^ e j) * b' / g' τ := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases hneg : e j < 0
      · simp only [if_pos hneg]
        have hpow : (a / g (σ τ)) ^ (-e j) ≤ (a' / g (σ τ)) ^ (-e j) := by
          apply Real.rpow_le_rpow
          · exact div_nonneg ha.le hgpos.le
          · exact div_le_div_of_nonneg_right haa' hgpos.le
          · exact neg_nonneg.mpr hneg.le
        have hfactor : 0 ≤ (d * b) / g (σ τ) :=
          div_nonneg (mul_nonneg hd hb) hgpos.le
        change (a / g (σ τ)) ^ (-e j) * (d * b) / g (σ τ) ≤
          (a' / g (σ τ)) ^ (-e j) * (d * b) / g (σ τ)
        calc
          (a / g (σ τ)) ^ (-e j) * (d * b) / g (σ τ) =
              (a / g (σ τ)) ^ (-e j) * ((d * b) / g (σ τ)) := by ring
          _ ≤ (a' / g (σ τ)) ^ (-e j) * ((d * b) / g (σ τ)) :=
            mul_le_mul_of_nonneg_right hpow hfactor
          _ = (a' / g (σ τ)) ^ (-e j) * (d * b) / g (σ τ) := by ring
      · simp [hneg]
    have hscale : d * (M * ∑ j, (if e j < 0 then (a / g (σ τ)) ^ (-e j)
          else (g (σ τ) / B) ^ e j) * b / g (σ τ)) =
        M * ∑ j, (if e j < 0 then (a / g' τ) ^ (-e j)
          else (g' τ / B) ^ e j) * b' / g' τ := by
      dsimp [g', b']
      calc
        d * (M * ∑ j, (if e j < 0 then (a / g (σ τ)) ^ (-e j)
            else (g (σ τ) / B) ^ e j) * b / g (σ τ)) =
            M * (d * ∑ j, (if e j < 0 then (a / g (σ τ)) ^ (-e j)
              else (g (σ τ) / B) ^ e j) * b / g (σ τ)) := by ring
        _ = M * ∑ j, (d * (if e j < 0 then (a / g (σ τ)) ^ (-e j)
              else (g (σ τ) / B) ^ e j) * b / g (σ τ)) := by
          rw [Finset.mul_sum]
          apply congrArg (fun x : ℝ => M * x)
          apply Finset.sum_congr rfl
          intro j hj
          ring
        _ = M * ∑ j, (if e j < 0 then (a / g (σ τ)) ^ (-e j)
              else (g (σ τ) / B) ^ e j) * (d * b) / g (σ τ) := by
          apply congrArg (fun x : ℝ => M * x)
          apply Finset.sum_congr rfl
          intro j hj
          ring
    calc
      ‖h' τ‖ = d * ‖h (σ τ)‖ := by
        simp [h', abs_of_nonneg hd]
      _ ≤ d * (M * ∑ j, (if e j < 0 then (a / g (σ τ)) ^ (-e j)
            else (g (σ τ) / B) ^ e j) * b / g (σ τ)) :=
          mul_le_mul_of_nonneg_left (hh (σ τ) hστ) hd
      _ = M * ∑ j, (if e j < 0 then (a / g' τ) ^ (-e j)
            else (g' τ / B) ^ e j) * b' / g' τ := hscale
      _ ≤ M * ∑ j, (if e j < 0 then (a' / g' τ) ^ (-e j)
            else (g' τ / B) ^ e j) * b' / g' τ :=
          mul_le_mul_of_nonneg_left hsum hM
  have hwhole := slow_integral_sum_le ha' hb' hB' he hg' hφ' hM hh'
  simpa [φ', σ, d] using hwhole

end Hilbert16.AdditiveA
