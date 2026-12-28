import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.CapPhiComp
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.CapPhiDifferentiable
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.CapPhiIdentity
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.EntireCapDefs
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.ExponentialDerivatives
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.InverseDerivatives
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RatioJets
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.VertCalc
/-!
# Jets of the entire cap when the gap is small

Source: 02-flags.tex:426–447,521–533.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Set

/-- Jets of the entire cap when the gap is small against the cap value: the cap is
`X φ(X/Y)` with `φ` entire, and every derivative of `φ(X/Y)` carries a factor `|X/Y|`. -/
theorem entireCap_jets_small {U : Set ℝ} (hU : IsOpen U) {X G : ℝ → ℂ} {c : ℂ} (hc : c ≠ 0)
    (hXs : VSm X U) (hGs : VSm G U) {w : ℝ} (hw : w ∈ U) {S : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hX : ∀ t, t ≤ S → ‖iteratedDeriv t X w‖ ≤ ‖X w‖)
    (hG : ∀ t, 1 ≤ t → t ≤ S → ‖iteratedDeriv t G w‖ ≤ M)
    (hsmall : 2 * ‖X w‖ < ‖c * Complex.exp (G w)‖) (r : ℕ) (hr1 : 1 ≤ r) (hrS : r ≤ S) :
    ‖iteratedDeriv r (fun v => c * Complex.exp (G v) *
        (1 - Complex.exp (-(X v / (c * Complex.exp (G v)))))) w‖ ≤
      capCoreConst S * min ‖X w‖ ‖c * Complex.exp (G w)‖ *
        (1 + min 1 (‖X w‖ / ‖c * Complex.exp (G w)‖) * capLambda S M) ^ r := by
  set Z : ℝ → ℂ := fun v => c⁻¹ * Complex.exp (-G v) with hZ_def
  set ζ : ℝ → ℂ := fun v => X v * Z v with hζ_def
  set Λ := capLambda S M with hΛ_def
  have hΛ1 : 1 ≤ Λ := capLambda_one_le S hM
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ1
  -- identities
  have hZY : ∀ v, X v / (c * Complex.exp (G v)) = ζ v := by
    intro v; simp only [ζ, Z]; rw [Complex.exp_neg]; field_simp
  have hfun : (fun v => c * Complex.exp (G v) *
      (1 - Complex.exp (-(X v / (c * Complex.exp (G v)))))) =
      fun v => X v * capPhi (ζ v) := by
    funext v
    rw [hZY v, one_sub_exp_neg_eq]
    simp only [ζ, Z]
    rw [Complex.exp_neg]
    field_simp
  -- smoothness
  have hGn : VSm (fun v => -G v) U := fun n => (hGs n).neg
  have hZs : VSm Z U := hGn.cexp.const_mul c⁻¹
  have hζs : VSm ζ U := hXs.mul hZs
  have hφs : VSm (fun v => capPhi (ζ v)) U := fun n =>
    ((capPhi_differentiable.contDiff (n := n)).restrict_scalars ℝ).comp_contDiffOn (hζs n)
  -- factorial factors
  have hfac : ∀ i, i ≤ S → (i.factorial : ℝ) * 4 ^ i * (1 + M) ^ i ≤ Λ := by
    intro i hi
    exact mul_le_mul (mul_le_mul (by exact_mod_cast Nat.factorial_le hi)
      (pow_le_pow_right₀ (by norm_num) hi) (by positivity) (by positivity))
      (pow_le_pow_right₀ (by linarith) hi) (by positivity) (by positivity)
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
  -- sizes
  set a := ‖X w‖ with ha_def
  set b := ‖c * Complex.exp (G w)‖ with hb_def
  have hb0 : 0 < b := by
    simp only [hb_def, norm_mul, Complex.norm_exp]
    exact mul_pos (norm_pos_iff.2 hc) (Real.exp_pos _)
  set s := ‖ζ w‖ with hs_def
  have hsab : s = a / b := by
    simp only [hs_def, ζ, Z, ha_def, hb_def, norm_mul, norm_inv, Complex.norm_exp,
      Complex.neg_re, Real.exp_neg]
    field_simp
  have hs0 : 0 ≤ s := norm_nonneg _
  have hab : a < b := by have := norm_nonneg (X w); linarith
  have hs12 : s ≤ 1 / 2 := by
    rw [hsab, div_le_iff₀ hb0]; linarith
  -- the ratio
  have hζd : ∀ t, t ≤ S → ‖iteratedDeriv t ζ w‖ ≤ 2 ^ t * (s * Λ) := by
    intro t ht
    have h := norm_iteratedDeriv_ratio_le hU hXs hZs hw hX hZd t ht
    have e : ‖X w‖ * (‖Z w‖ * Λ) = s * Λ := by simp only [hs_def, ζ, norm_mul]; ring
    rwa [e] at h
  set D := 2 * (1 + s * Λ) with hD_def
  have hD1 : 1 ≤ D := by have : 0 ≤ s * Λ := mul_nonneg hs0 hΛ0; simp only [hD_def]; linarith
  have hDi : ∀ i, 1 ≤ i → i ≤ S → ‖iteratedDeriv i ζ w‖ ≤ D ^ i := by
    intro i hi1 hiS
    refine (hζd i hiS).trans ?_
    rw [hD_def, mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h1 : 1 + s * Λ ≤ (1 + s * Λ) ^ i := by
      calc 1 + s * Λ = (1 + s * Λ) ^ 1 := (pow_one _).symm
        _ ≤ (1 + s * Λ) ^ i := pow_le_pow_right₀ (by nlinarith) hi1
    linarith
  -- Leibniz
  have hφd : ∀ j, j ≤ r → ‖iteratedDeriv j (fun v => capPhi (ζ v)) w‖ ≤
      (r.factorial : ℝ) * ((r.factorial : ℝ) * 2 * 2 ^ r) * D ^ r := by
    intro j hj
    refine (norm_iteratedDeriv_capPhi_comp_le hU hζs hw hs12 j
      (fun i hi1 hij => hDi i hi1 (hij.trans (hj.trans hrS)))).trans ?_
    have hf : (j.factorial : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_le hj
    have h2 : (2 : ℝ) ^ j ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hj
    have hDj : D ^ j ≤ D ^ r := pow_le_pow_right₀ hD1 hj
    apply mul_le_mul (mul_le_mul hf (mul_le_mul (mul_le_mul_of_nonneg_right hf (by norm_num)) h2
      (by positivity) (by positivity)) (by positivity) (by positivity)) hDj (by positivity)
      (by positivity)
  rw [hfun]
  refine (norm_iteratedDeriv_mul_le (𝕜 := ℝ) hU hXs hφs hw r).trans ?_
  set K := (r.factorial : ℝ) * ((r.factorial : ℝ) * 2 * 2 ^ r) * D ^ r with hK_def
  have hterm : ∀ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * ‖iteratedDeriv i X w‖ *
      ‖iteratedDeriv (r - i) (fun v => capPhi (ζ v)) w‖ ≤ (r.choose i : ℝ) * (a * K) := by
    intro i hi
    have hi' : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hX i (hi'.trans hrS)) (hφd (r - i) (Nat.sub_le r i))
      (norm_nonneg _) (norm_nonneg _)) (by positivity)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hchoose : (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ)) = 2 ^ r := by
    exact_mod_cast Nat.sum_range_choose r
  have hab1 : a / b ≤ 1 := by rw [div_le_one hb0]; exact hab.le
  rw [hchoose, min_eq_left hab.le, min_eq_right hab1, ← hsab]
  have hfr : (r.factorial : ℝ) ≤ S.factorial := by exact_mod_cast Nat.factorial_le hrS
  have h2r : (2 : ℝ) ^ r ≤ 2 ^ S := pow_le_pow_right₀ (by norm_num) hrS
  have hQ0 : 0 ≤ (1 + s * Λ) ^ r := by positivity
  have hcoef : (2 : ℝ) ^ r * ((r.factorial : ℝ) * ((r.factorial : ℝ) * 2 * 2 ^ r) * 2 ^ r) ≤
      capCoreConst S := by
    unfold capCoreConst
    have hf0 : (0 : ℝ) ≤ r.factorial := by positivity
    have e : (2 : ℝ) ^ r * ((r.factorial : ℝ) * ((r.factorial : ℝ) * 2 * 2 ^ r) * 2 ^ r) =
        2 * (r.factorial : ℝ) ^ 2 * (2 ^ r) ^ 3 := by ring
    rw [e]
    have h1 : (r.factorial : ℝ) ^ 2 ≤ (S.factorial : ℝ) ^ 2 := pow_le_pow_left₀ hf0 hfr 2
    have h3 : ((2 : ℝ) ^ r) ^ 3 ≤ 32 ^ S := by
      calc ((2 : ℝ) ^ r) ^ 3 ≤ ((2 : ℝ) ^ S) ^ 3 := pow_le_pow_left₀ (by positivity) h2r 3
        _ = 8 ^ S := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        _ ≤ 32 ^ S := pow_le_pow_left₀ (by norm_num) (by norm_num) S
    have hE : (1 : ℝ) ≤ 2 ^ ((S + 1) * S) := one_le_pow₀ (by norm_num)
    have hp : 0 ≤ (r.factorial : ℝ) ^ 2 := by positivity
    calc 2 * (r.factorial : ℝ) ^ 2 * (2 ^ r) ^ 3 ≤ 16 * (S.factorial : ℝ) ^ 2 * 32 ^ S * 1 := by
          rw [mul_one]
          apply mul_le_mul (mul_le_mul (by norm_num) h1 hp (by norm_num)) h3 (by positivity)
            (by positivity)
      _ ≤ 16 * (S.factorial : ℝ) ^ 2 * 32 ^ S * 2 ^ ((S + 1) * S) :=
          mul_le_mul_of_nonneg_left hE (by positivity)
      _ = 16 * 32 ^ S * (S.factorial : ℝ) ^ 2 * 2 ^ ((S + 1) * S) := by ring
  calc 2 ^ r * (a * K) = (2 ^ r * ((r.factorial : ℝ) * ((r.factorial : ℝ) * 2 * 2 ^ r) * 2 ^ r)) *
        a * (1 + s * Λ) ^ r := by rw [hK_def, hD_def, mul_pow]; ring
    _ ≤ capCoreConst S * a * (1 + s * Λ) ^ r := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)) hQ0

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis
