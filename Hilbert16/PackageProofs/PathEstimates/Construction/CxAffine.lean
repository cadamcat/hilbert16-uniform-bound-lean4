import Hilbert16.PackageProofs.PathEstimates.Construction.CxGood
import Hilbert16.PackageProofs.PathEstimates.Construction.CxFree
/-!
# Vertical control of affine exponential sums

Vertical jets of `∑ c_l exp (g_l) + β` along a band segment are bounded by
the leading scale `Z_{j₀}` times a polylogarithm, when the later band
logarithms are controlled.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimates

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J : ℕ} {V : ControlledPathVariations X J} {S : ℕ}

/-- `Z plog P Z ≤ (2^P / λ) f plog P f` when `λ Z ≤ f`. -/
theorem plog_scale {Z f lam : ℝ} {P : ℕ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hZ : lam * Z ≤ f)
    (hZ1 : 1 ≤ Z) (hf : 1 / lam ≤ f) : Z * plog P Z ≤ 2 ^ P / lam * (f * plog P f) := by
  have hZf : Z ≤ f / lam := by rw [le_div_iff₀ hlam]; linarith
  have h1 := plog_mono hZ1 hZf P
  have h2 := plog_div_le hlam hlam1 hf P
  have hpl := plog_nonneg hZ1 P
  have hf0 : 0 ≤ f / lam := le_trans (by linarith) hZf
  calc Z * plog P Z ≤ (f / lam) * (2 ^ P * plog P f) := mul_le_mul hZf (h1.trans h2) hpl hf0
    _ = 2 ^ P / lam * (f * plog P f) := by ring

/-- Vertical jets of an exponential of a controlled logarithm. -/
theorem vexp_term {g : ℝ → ℂ} {U : Set ℝ} (hU : IsOpen U) {K f : ℝ} {P : ℕ} (hK : 0 ≤ K)
    (hf : 1 ≤ f) (hg : VJ S (K * f * plog P f) g U) (hgs : VSm g U) (hR : ∀ w ∈ U, (g w).re ≤ f + 1) :
    VJ S (Real.exp 1 * ((S.factorial : ℝ) * 4 ^ S * (1 + K) ^ S) * Real.exp f *
      plog ((P + 1) * S) (Real.exp f)) (fun w => Complex.exp (g w)) U := by
  have hM : 0 ≤ K * f * plog P f := by have := plog_nonneg hf P; positivity
  refine (hg.cexp hU hgs hM hR).mono ?_
  have h1 : 1 + K * f * plog P f ≤ (1 + K) * (1 + f) ^ (P + 1) := by
    have := mul_plog_le hf P
    have h2 : K * f * plog P f ≤ K * (1 + f) ^ (P + 1) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this hK
    have : 1 ≤ (1 + f) ^ (P + 1) := one_le_pow₀ (by linarith)
    nlinarith
  have h3 : (1 + K * f * plog P f) ^ S ≤ (1 + K) ^ S * plog ((P + 1) * S) (Real.exp f) := by
    rw [plog_exp, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1 S
  rw [Real.exp_add]
  have := Real.exp_pos f
  have : 0 ≤ (S.factorial : ℝ) * 4 ^ S := by positivity
  calc Real.exp f * Real.exp 1 * ((S.factorial : ℝ) * 4 ^ S * (1 + K * f * plog P f) ^ S)
      ≤ Real.exp f * Real.exp 1 * ((S.factorial : ℝ) * 4 ^ S *
          ((1 + K) ^ S * plog ((P + 1) * S) (Real.exp f))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left h3 this
    _ = _ := by ring

end Hilbert16.PackageProofs.PathEstimates
