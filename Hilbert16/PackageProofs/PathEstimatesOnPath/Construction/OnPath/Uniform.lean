import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxInduction
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.UniformBounds
/-!
# Uniform constants and elementary error bounds

Finitely many monotone tail bounds have common constants; polylogarithmic
factors are absorbed into `e^(-u/2)` once the logarithms exceed `e^u`.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath

open Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Hilbert16.Blueprint
open Set Filter
open scoped Topology



/-- The bound behind the free-input jets. -/
theorem free_arith {K D f : ℝ} {P S : ℕ} (hK : 0 ≤ K) (hD1 : 1 ≤ D)
    (hD : ∀ y, 0 ≤ y → (1 + y) ^ (P + 1) ≤ D * Real.exp (y / 2)) (hf : 1 ≤ f) :
    Real.exp (f + 1) * ((S.factorial : ℝ) * 4 ^ S * (1 + K * f * plog P f) ^ S) ≤
      Real.exp ((Real.log (Real.exp 1 * ((S.factorial : ℝ) * 4 ^ S * ((1 + K) ^ S * D ^ S))) +
        1 + S / 2) * f) := by
  set Q := Real.exp 1 * ((S.factorial : ℝ) * 4 ^ S * ((1 + K) ^ S * D ^ S)) with hQ
  have a1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have a2 : (1 : ℝ) ≤ S.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero S)
  have a3 : (1 : ℝ) ≤ 4 ^ S := one_le_pow₀ (by norm_num)
  have a4 : (1 : ℝ) ≤ (1 + K) ^ S := one_le_pow₀ (by linarith)
  have a5 : 1 ≤ D ^ S := one_le_pow₀ hD1
  have hQ1 : 1 ≤ Q := one_le_mul_of_one_le_of_one_le a1
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a2 a3)
      (one_le_mul_of_one_le_of_one_le a4 a5))
  have hQ0 : 0 < Q := by linarith
  have hlQ := Real.log_nonneg hQ1
  have he := Real.exp_pos (f / 2)
  have he1 : 1 ≤ Real.exp (f / 2) := Real.one_le_exp (by linarith)
  have hM : 1 + K * f * plog P f ≤ (1 + K) * D * Real.exp (f / 2) := by
    have h1 := mul_plog_le hf P
    have h2 := hD f (by linarith)
    have h3 : K * f * plog P f ≤ K * (D * Real.exp (f / 2)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h1.trans h2) hK
    have h4 : 1 ≤ D * Real.exp (f / 2) := by nlinarith
    nlinarith
  have hM0 : 0 ≤ 1 + K * f * plog P f := by
    have := plog_nonneg hf P; have : 0 ≤ K * f := by nlinarith
    nlinarith
  have hpow : (1 + K * f * plog P f) ^ S ≤ (1 + K) ^ S * D ^ S * Real.exp (S * (f / 2)) := by
    calc (1 + K * f * plog P f) ^ S ≤ ((1 + K) * D * Real.exp (f / 2)) ^ S :=
          pow_le_pow_left₀ hM0 hM S
      _ = (1 + K) ^ S * D ^ S * Real.exp (S * (f / 2)) := by
          rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
  have hQf : Q ≤ Real.exp (Real.log Q * f) := by
    calc Q = Real.exp (Real.log Q) := (Real.exp_log hQ0).symm
      _ ≤ Real.exp (Real.log Q * f) := Real.exp_le_exp.2 (by nlinarith)
  have hS0 : 0 ≤ (S.factorial : ℝ) * 4 ^ S := by positivity
  calc Real.exp (f + 1) * ((S.factorial : ℝ) * 4 ^ S * (1 + K * f * plog P f) ^ S)
      ≤ Real.exp (f + 1) * ((S.factorial : ℝ) * 4 ^ S *
          ((1 + K) ^ S * D ^ S * Real.exp (S * (f / 2)))) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left hpow hS0
    _ = Q * (Real.exp f * Real.exp (S * (f / 2))) := by
        rw [hQ, Real.exp_add]; ring
    _ ≤ Real.exp (Real.log Q * f) * (Real.exp f * Real.exp (S * (f / 2))) :=
        mul_le_mul_of_nonneg_right hQf (by positivity)
    _ = Real.exp ((Real.log Q + 1 + S / 2) * f) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf

/-- The logarithmic bound behind the exceptional estimate. -/
theorem exc_arith {Λ K fi fj ent C : ℝ} {P : ℕ} (hK : 0 ≤ K) (hfi : 1 ≤ fi) (hfj : 0 ≤ fj)
    (hΛ : Λ ≤ K * fi * plog P fi) (hΛ0 : 0 ≤ Λ)
    (hlog : Real.log (1 + (fi - fj)) ≤ C * ent + C * fj) (hent : 1 / 2 ≤ ent) (hC : 0 ≤ C)
    (hg : 0 ≤ fi - fj) :
    Real.log (2 + Λ) ≤ (2 * Real.log (2 + K) + (P + 1) * C) * ent + (P + 1) * (C + 1) * fj := by
  set X := (1 + fi) ^ (P + 1) with hX
  have hX1 : 1 ≤ X := one_le_pow₀ (by linarith)
  have hΛX : Λ ≤ K * X := by
    have := mul_plog_le hfi P
    calc Λ ≤ K * fi * plog P fi := hΛ
      _ = K * (fi * plog P fi) := by ring
      _ ≤ K * X := mul_le_mul_of_nonneg_left this hK
  have h2 : 2 + Λ ≤ (2 + K) * X := by nlinarith
  have hl1 : Real.log (2 + Λ) ≤ Real.log (2 + K) + (P + 1) * Real.log (1 + fi) := by
    have := Real.log_le_log (by linarith) h2
    rw [Real.log_mul (by linarith) (by linarith), hX, Real.log_pow] at this
    push_cast at this
    linarith
  have hl2 : Real.log (1 + fi) ≤ Real.log (1 + fj) + Real.log (1 + (fi - fj)) := by
    rw [← Real.log_mul (by linarith) (by linarith)]
    exact Real.log_le_log (by linarith) (by nlinarith)
  have hl3 : Real.log (1 + fj) ≤ fj := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + fj by linarith); linarith
  have hlK : 0 ≤ Real.log (2 + K) := Real.log_nonneg (by linarith)
  have hl4 : Real.log (2 + K) ≤ 2 * Real.log (2 + K) * ent := by nlinarith
  have hP : (0 : ℝ) ≤ P + 1 := by positivity
  have h5 : (P + 1) * Real.log (1 + fi) ≤ (P + 1) * (fj + (C * ent + C * fj)) :=
    mul_le_mul_of_nonneg_left (by linarith) hP
  nlinarith

/-- The polynomial loss behind the exceptional modulus. -/
theorem exc_err {Ce D f u : ℝ} {p : ℕ} (hCe : 0 ≤ Ce)
    (hD : ∀ y, 0 ≤ y → (1 + y) ^ (p + 1) ≤ D * Real.exp (y / 2)) (hf : 0 ≤ f)
    (hu : Real.exp u ≤ f) :
    Ce * f ≤ Ce * D * Real.exp (-(Real.exp u / 2)) * Real.exp f / (1 + f) ^ p := by
  have hpos : 0 < (1 + f) ^ p := by positivity
  have h1 : f * (1 + f) ^ p ≤ (1 + f) ^ (p + 1) := by
    rw [pow_succ]; nlinarith
  have h2 := hD f hf
  have h3 : Real.exp (f / 2) ≤ Real.exp (-(Real.exp u / 2)) * Real.exp f := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hD0 : 0 ≤ D := by
    have := hD 0 le_rfl
    simp at this
    linarith
  have h4 : f * (1 + f) ^ p ≤ D * Real.exp (-(Real.exp u / 2)) * Real.exp f := by
    calc f * (1 + f) ^ p ≤ D * Real.exp (f / 2) := h1.trans h2
      _ ≤ D * (Real.exp (-(Real.exp u / 2)) * Real.exp f) := mul_le_mul_of_nonneg_left h3 hD0
      _ = _ := by ring
  have h5 : f ≤ D * Real.exp (-(Real.exp u / 2)) * Real.exp f / (1 + f) ^ p := by
    rw [le_div_iff₀ hpos]; exact h4
  calc Ce * f ≤ Ce * (D * Real.exp (-(Real.exp u / 2)) * Real.exp f / (1 + f) ^ p) :=
        mul_le_mul_of_nonneg_left h5 hCe
    _ = _ := by ring

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath
