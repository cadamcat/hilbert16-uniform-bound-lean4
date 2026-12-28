import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.EntireCapDefs
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.ExpNegPow
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.ExponentialDerivatives
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RatioJets
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.VertCalc
/-!
# Jets of the entire cap when the gap is not small

Source: 02-flags.tex:426–447,521–533.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Set

/-- The numerical constant of the large-gap jet bound is below `capCoreConst`. -/
theorem capCore_large_coef (S : ℕ) :
    2 * (2 ^ S + 2 ^ (S + 1) * (S.factorial : ℝ) ^ 2 * 4 ^ S * 2 ^ ((S + 2) * S)) ≤
      capCoreConst S := by
  unfold capCoreConst
  have e1 : (2 : ℝ) ^ ((S + 2) * S) = 2 ^ S * 2 ^ ((S + 1) * S) := by
    rw [← pow_add]; congr 1; ring
  have e2 : (32 : ℝ) ^ S = 2 ^ S * 4 ^ S * 4 ^ S := by
    rw [← mul_pow, ← mul_pow]; norm_num
  rw [e1, e2, pow_succ (2 : ℝ) S]
  have hT : (1 : ℝ) ≤ 2 ^ S := one_le_pow₀ (by norm_num)
  have hF : (1 : ℝ) ≤ 4 ^ S := one_le_pow₀ (by norm_num)
  have hf1 : (1 : ℝ) ≤ (S.factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero S)
  have hf : (1 : ℝ) ≤ (S.factorial : ℝ) ^ 2 := one_le_pow₀ hf1
  have hE : (1 : ℝ) ≤ 2 ^ ((S + 1) * S) := one_le_pow₀ (by norm_num)
  have hTF : (2 : ℝ) ^ S ≤ 4 ^ S := pow_le_pow_left₀ (by norm_num) (by norm_num) S
  generalize (2 : ℝ) ^ S = T at *
  generalize (4 : ℝ) ^ S = F4 at *
  generalize (S.factorial : ℝ) ^ 2 = f2 at *
  generalize (2 : ℝ) ^ ((S + 1) * S) = E at *
  have hW : 1 ≤ F4 * f2 * E := by
    have h1 := mul_le_mul hF hf zero_le_one (by linarith)
    have h2 := mul_le_mul h1 hE zero_le_one (by linarith)
    linarith
  have hP : 1 ≤ F4 * (F4 * f2 * E) := by
    have := mul_le_mul hF hW zero_le_one (by linarith)
    linarith
  have hA : T ≤ T * (F4 * (F4 * f2 * E)) := le_mul_of_one_le_right (by linarith) hP
  have hB : T * T * (F4 * f2 * E) ≤ T * F4 * (F4 * f2 * E) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTF (by linarith)) (by linarith)
  have e3 : 2 * (T + T * 2 * f2 * F4 * (T * E)) = 2 * T + 4 * (T * T * (F4 * f2 * E)) := by ring
  have e4 : 16 * (T * F4 * F4) * f2 * E = 16 * (T * (F4 * (F4 * f2 * E))) := by ring
  have e5 : T * F4 * (F4 * f2 * E) = T * (F4 * (F4 * f2 * E)) := by ring
  rw [e3, e4]
  rw [e5] at hB
  linarith

/-- Jets of the entire cap when the gap is not small against the cap value and their ratio lies
in the sector `Re ζ ≥ |ζ|/2`: the cap is `Y - c e^(G - X/Y)`, and `e^(-|ζ|/2)` absorbs the powers of
`|ζ|` carried by the jets of `X/Y`. -/
theorem entireCap_jets_large {U : Set ℝ} (hU : IsOpen U) {X G : ℝ → ℂ} {c : ℂ} (hc : c ≠ 0)
    (hXs : VSm X U) (hGs : VSm G U) {w : ℝ} (hw : w ∈ U) {S : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hX : ∀ t, t ≤ S → ‖iteratedDeriv t X w‖ ≤ ‖X w‖)
    (hG : ∀ t, 1 ≤ t → t ≤ S → ‖iteratedDeriv t G w‖ ≤ M)
    (hlarge : ‖c * Complex.exp (G w)‖ ≤ 2 * ‖X w‖)
    (hsector : ‖X w / (c * Complex.exp (G w))‖ / 2 ≤ (X w / (c * Complex.exp (G w))).re)
    (r : ℕ) (hr1 : 1 ≤ r) (hrS : r ≤ S) :
    ‖iteratedDeriv r (fun v => c * Complex.exp (G v) *
        (1 - Complex.exp (-(X v / (c * Complex.exp (G v)))))) w‖ ≤
      capCoreConst S * min ‖X w‖ ‖c * Complex.exp (G w)‖ *
        (1 + min 1 (‖X w‖ / ‖c * Complex.exp (G w)‖) * capLambda S M) ^ r := by
  set Y : ℝ → ℂ := fun v => c * Complex.exp (G v) with hY_def
  set Z : ℝ → ℂ := fun v => c⁻¹ * Complex.exp (-G v) with hZ_def
  set ζ : ℝ → ℂ := fun v => X v * Z v with hζ_def
  set Λ := capLambda S M with hΛ_def
  have hΛ1 : 1 ≤ Λ := capLambda_one_le S hM
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ1
  have hS1 : 1 ≤ S := hr1.trans hrS
  set a := ‖X w‖ with ha_def
  set b := ‖c * Complex.exp (G w)‖ with hb_def
  -- identities
  have hZY : ∀ v, X v / (c * Complex.exp (G v)) = ζ v := by
    intro v; simp only [ζ, Z]; rw [Complex.exp_neg]; field_simp
  have hfun : (fun v => c * Complex.exp (G v) *
      (1 - Complex.exp (-(X v / (c * Complex.exp (G v)))))) =
      fun v => Y v - c * Complex.exp (G v - ζ v) := by
    funext v
    rw [hZY v, Complex.exp_sub, Complex.exp_neg]
    simp only [Y]
    field_simp
  -- smoothness
  have hYs : VSm Y U := hGs.cexp.const_mul c
  have hGn : VSm (fun v => -G v) U := fun n => (hGs n).neg
  have hZs : VSm Z U := hGn.cexp.const_mul c⁻¹
  have hζs : VSm ζ U := hXs.mul hZs
  have hHs : VSm (fun v => G v - ζ v) U := hGs.sub hζs
  have hEs : VSm (fun v => c * Complex.exp (G v - ζ v)) U := hHs.cexp.const_mul c
  -- factorial factors
  have hfac : ∀ i, i ≤ S → (i.factorial : ℝ) * 4 ^ i * (1 + M) ^ i ≤ Λ := by
    intro i hi
    exact mul_le_mul (mul_le_mul (by exact_mod_cast Nat.factorial_le hi)
      (pow_le_pow_right₀ (by norm_num) hi) (by positivity) (by positivity))
      (pow_le_pow_right₀ (by linarith) hi) (by positivity) (by positivity)
  -- the cap value
  have hYd : ‖iteratedDeriv r Y w‖ ≤ b * Λ := by
    rw [hY_def, iteratedDeriv_const_mul c (hGs.cexp.contDiffAt hU hw r), norm_mul]
    have hb := norm_iteratedDeriv_cexp_le (𝕜 := ℝ) hU hGs hw r hM
      (fun t ht1 htr => hG t ht1 (htr.trans hrS))
    calc ‖c‖ * ‖iteratedDeriv r (fun v => Complex.exp (G v)) w‖
        ≤ ‖c‖ * (‖Complex.exp (G w)‖ * Λ) := by
          refine mul_le_mul_of_nonneg_left (hb.trans ?_) (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left (hfac r hrS) (norm_nonneg _)
      _ = b * Λ := by simp only [hb_def, norm_mul]; ring
  -- the inverse cap value
  have hZd : ∀ i, i ≤ S → ‖iteratedDeriv i Z w‖ ≤ ‖Z w‖ * Λ := by
    intro i hi
    rw [hZ_def, iteratedDeriv_const_mul c⁻¹ (hGn.cexp.contDiffAt hU hw i), norm_mul]
    have hb := norm_iteratedDeriv_cexp_le (𝕜 := ℝ) hU hGn hw i hM
      (fun t ht1 hti => by rw [iteratedDeriv_fun_neg, norm_neg]; exact hG t ht1 (hti.trans hi))
    calc ‖c⁻¹‖ * ‖iteratedDeriv i (fun v => Complex.exp (-G v)) w‖
        ≤ ‖c⁻¹‖ * (‖Complex.exp (-G w)‖ * Λ) := by
          refine mul_le_mul_of_nonneg_left (hb.trans ?_) (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left (hfac i hi) (norm_nonneg _)
      _ = ‖c⁻¹ * Complex.exp (-G w)‖ * Λ := by rw [norm_mul]; ring
  -- the ratio
  set s := ‖ζ w‖ with hs_def
  have hζd : ∀ t, t ≤ S → ‖iteratedDeriv t ζ w‖ ≤ 2 ^ t * (s * Λ) := by
    intro t ht
    have h := norm_iteratedDeriv_ratio_le hU hXs hZs hw hX hZd t ht
    have e : ‖X w‖ * (‖Z w‖ * Λ) = s * Λ := by simp only [hs_def, ζ, norm_mul]; ring
    rwa [e] at h
  -- the exponent `G - ζ`
  have hHd : ∀ t, 1 ≤ t → t ≤ r → ‖iteratedDeriv t (fun v => G v - ζ v) w‖ ≤
      M + 2 ^ S * (s * Λ) := by
    intro t ht1 htr
    rw [show (fun v => G v - ζ v) = G - ζ from rfl,
      iteratedDeriv_sub (hGs.contDiffAt hU hw t) (hζs.contDiffAt hU hw t)]
    refine (norm_sub_le _ _).trans (add_le_add (hG t ht1 (htr.trans hrS)) ?_)
    exact (hζd t (htr.trans hrS)).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (htr.trans hrS)) (by positivity))
  have hM' : 0 ≤ M + 2 ^ S * (s * Λ) := by positivity
  have hEd : ‖iteratedDeriv r (fun v => c * Complex.exp (G v - ζ v)) w‖ ≤
      ‖c‖ * (‖Complex.exp (G w - ζ w)‖ *
        ((r.factorial : ℝ) * 4 ^ r * (1 + (M + 2 ^ S * (s * Λ))) ^ r)) := by
    rw [iteratedDeriv_const_mul c (hHs.cexp.contDiffAt hU hw r), norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_iteratedDeriv_cexp_le (𝕜 := ℝ) hU hHs hw r hM' hHd)
      (norm_nonneg _)
  -- sizes
  have hb0 : 0 < b := by
    simp only [hb_def, norm_mul, Complex.norm_exp]
    exact mul_pos (norm_pos_iff.2 hc) (Real.exp_pos _)
  have hnE : ‖c‖ * ‖Complex.exp (G w - ζ w)‖ = b * Real.exp (-(ζ w).re) := by
    simp only [hb_def, norm_mul, Complex.norm_exp, Complex.sub_re, Real.exp_sub, Real.exp_neg]
    field_simp
  have hsec : s / 2 ≤ (ζ w).re := by rw [hs_def, ← hZY w]; exact hsector
  have hexp : Real.exp (-(ζ w).re) ≤ Real.exp (-(s / 2)) := Real.exp_le_exp.2 (by linarith)
  have h1M : 1 + M ≤ Λ := by
    have h1 : 1 + M ≤ (1 + M) ^ S := by
      calc 1 + M = (1 + M) ^ 1 := (pow_one _).symm
        _ ≤ (1 + M) ^ S := pow_le_pow_right₀ (by linarith) hS1
    refine h1.trans ?_
    have := hfac S le_rfl
    have hf1 : (1 : ℝ) ≤ (S.factorial : ℝ) * 4 ^ S := by
      have : (1 : ℝ) ≤ S.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero S)
      have : (1 : ℝ) ≤ 4 ^ S := one_le_pow₀ (by norm_num)
      nlinarith
    have : 0 ≤ (1 + M) ^ S := by positivity
    calc (1 + M) ^ S = 1 * (1 + M) ^ S := (one_mul _).symm
      _ ≤ (S.factorial : ℝ) * 4 ^ S * (1 + M) ^ S := mul_le_mul_of_nonneg_right hf1 this
      _ = Λ := rfl
  have h2S : (1 : ℝ) ≤ 2 ^ S := one_le_pow₀ (by norm_num)
  have hs0 : 0 ≤ s := norm_nonneg _
  have hbase : 1 + (M + 2 ^ S * (s * Λ)) ≤ (1 + s) * (2 ^ (S + 1) * Λ) := by
    have e : (1 + s) * (2 ^ (S + 1) * Λ) = 2 * 2 ^ S * Λ + 2 * 2 ^ S * (s * Λ) := by ring
    rw [e]
    have h3 : Λ ≤ 2 * 2 ^ S * Λ := by nlinarith
    have h4 : 2 ^ S * (s * Λ) ≤ 2 * 2 ^ S * (s * Λ) := by
      have : 0 ≤ 2 ^ S * (s * Λ) := by positivity
      linarith
    linarith
  have hpow : (1 + (M + 2 ^ S * (s * Λ))) ^ r ≤ (1 + s) ^ r * (2 ^ (S + 1) * Λ) ^ r := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hbase r
  have hEN := exp_neg_half_mul_pow_le hs0 r
  -- the second term
  have hsecond : ‖iteratedDeriv r (fun v => c * Complex.exp (G v - ζ v)) w‖ ≤
      b * ((2 ^ (r + 1) * (r.factorial : ℝ)) * ((r.factorial : ℝ) * 4 ^ r) *
        (2 ^ (S + 1) * Λ) ^ r) := by
    refine hEd.trans ?_
    rw [← mul_assoc, hnE]
    have hA : 0 ≤ (r.factorial : ℝ) * 4 ^ r := by positivity
    calc b * Real.exp (-(ζ w).re) * ((r.factorial : ℝ) * 4 ^ r * (1 + (M + 2 ^ S * (s * Λ))) ^ r)
        ≤ b * Real.exp (-(s / 2)) * ((r.factorial : ℝ) * 4 ^ r *
            ((1 + s) ^ r * (2 ^ (S + 1) * Λ) ^ r)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hexp hb0.le)
            (mul_le_mul_of_nonneg_left hpow hA) (by positivity) (by positivity)
      _ = b * ((Real.exp (-(s / 2)) * (1 + s) ^ r) * ((r.factorial : ℝ) * 4 ^ r) *
            (2 ^ (S + 1) * Λ) ^ r) := by ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hb0.le
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hEN hA
  -- assembly
  have hsplit : iteratedDeriv r (fun v => c * Complex.exp (G v) *
      (1 - Complex.exp (-(X v / (c * Complex.exp (G v)))))) w =
      iteratedDeriv r Y w - iteratedDeriv r (fun v => c * Complex.exp (G v - ζ v)) w := by
    rw [hfun, show (fun v => Y v - c * Complex.exp (G v - ζ v)) =
      Y - (fun v => c * Complex.exp (G v - ζ v)) from rfl,
      iteratedDeriv_sub (hYs.contDiffAt hU hw r) (hEs.contDiffAt hU hw r)]
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  -- final comparison
  set Q := 1 + min 1 (a / b) * Λ with hQ_def
  have hmin_half : 1 / 2 ≤ min 1 (a / b) := by
    refine le_min (by norm_num) ?_
    rw [le_div_iff₀ hb0]; linarith
  have hΛQ : Λ ≤ 2 * Q := by
    have : Λ / 2 ≤ min 1 (a / b) * Λ := by nlinarith
    simp only [hQ_def]; linarith
  have hQ1 : 1 ≤ Q := by
    have : 0 ≤ min 1 (a / b) * Λ := mul_nonneg (by linarith) hΛ0
    simp only [hQ_def]; linarith
  have hbmin : b ≤ 2 * min a b := by
    rcases le_total a b with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hΛr : Λ ≤ 2 ^ S * Q ^ r := by
    have h1 : Λ ≤ Λ ^ r := by
      calc Λ = Λ ^ 1 := (pow_one _).symm
        _ ≤ Λ ^ r := pow_le_pow_right₀ hΛ1 hr1
    have h2 : Λ ^ r ≤ (2 * Q) ^ r := pow_le_pow_left₀ hΛ0 hΛQ r
    rw [mul_pow] at h2
    have h3 : (2 : ℝ) ^ r ≤ 2 ^ S := pow_le_pow_right₀ (by norm_num) hrS
    have : 0 ≤ Q ^ r := by positivity
    nlinarith
  have hΛr2 : (2 ^ (S + 1) * Λ) ^ r ≤ 2 ^ ((S + 2) * S) * Q ^ r := by
    have h1 : 2 ^ (S + 1) * Λ ≤ 2 ^ (S + 2) * Q := by
      have : (2 : ℝ) ^ (S + 2) = 2 ^ (S + 1) * 2 := by ring
      rw [this, mul_assoc]
      exact mul_le_mul_of_nonneg_left hΛQ (by positivity)
    calc (2 ^ (S + 1) * Λ) ^ r ≤ (2 ^ (S + 2) * Q) ^ r := pow_le_pow_left₀ (by positivity) h1 r
      _ = (2 ^ (S + 2)) ^ r * Q ^ r := mul_pow _ _ _
      _ ≤ (2 ^ (S + 2)) ^ S * Q ^ r :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hrS)
            (by positivity)
      _ = 2 ^ ((S + 2) * S) * Q ^ r := by rw [← pow_mul]
  have hfr : (r.factorial : ℝ) ≤ S.factorial := by exact_mod_cast Nat.factorial_le hrS
  have h4r : (4 : ℝ) ^ r ≤ 4 ^ S := pow_le_pow_right₀ (by norm_num) hrS
  have h2r : (2 : ℝ) ^ (r + 1) ≤ 2 ^ (S + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hcoef : (2 ^ (r + 1) * (r.factorial : ℝ)) * ((r.factorial : ℝ) * 4 ^ r) ≤
      (2 ^ (S + 1) * (S.factorial : ℝ)) * ((S.factorial : ℝ) * 4 ^ S) := by
    apply mul_le_mul (mul_le_mul h2r hfr (by positivity) (by positivity))
      (mul_le_mul hfr h4r (by positivity) (by positivity)) (by positivity) (by positivity)
  have hQr : 0 ≤ Q ^ r := by positivity
  have hmin0 : 0 ≤ min a b := le_min (norm_nonneg _) hb0.le
  calc ‖iteratedDeriv r Y w‖ + ‖iteratedDeriv r (fun v => c * Complex.exp (G v - ζ v)) w‖
      ≤ b * Λ + b * ((2 ^ (r + 1) * (r.factorial : ℝ)) * ((r.factorial : ℝ) * 4 ^ r) *
          (2 ^ (S + 1) * Λ) ^ r) := add_le_add hYd hsecond
    _ ≤ b * (2 ^ S * Q ^ r) + b * ((2 ^ (S + 1) * (S.factorial : ℝ)) *
          ((S.factorial : ℝ) * 4 ^ S) * (2 ^ ((S + 2) * S) * Q ^ r)) := by
        apply add_le_add (mul_le_mul_of_nonneg_left hΛr hb0.le)
        apply mul_le_mul_of_nonneg_left _ hb0.le
        exact mul_le_mul hcoef hΛr2 (by positivity) (by positivity)
    _ = b * Q ^ r * (2 ^ S + 2 ^ (S + 1) * (S.factorial : ℝ) ^ 2 * 4 ^ S * 2 ^ ((S + 2) * S)) := by
        ring
    _ ≤ (2 * min a b) * Q ^ r *
          (2 ^ S + 2 ^ (S + 1) * (S.factorial : ℝ) ^ 2 * 4 ^ S * 2 ^ ((S + 2) * S)) := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbmin hQr) (by positivity)
    _ ≤ capCoreConst S * min a b * Q ^ r := by
        have hkey := capCore_large_coef S
        calc (2 * min a b) * Q ^ r *
              (2 ^ S + 2 ^ (S + 1) * (S.factorial : ℝ) ^ 2 * 4 ^ S * 2 ^ ((S + 2) * S))
            = (2 * (2 ^ S + 2 ^ (S + 1) * (S.factorial : ℝ) ^ 2 * 4 ^ S * 2 ^ ((S + 2) * S))) *
                min a b * Q ^ r := by ring
          _ ≤ capCoreConst S * min a b * Q ^ r := by
              apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkey hmin0) hQr

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis
