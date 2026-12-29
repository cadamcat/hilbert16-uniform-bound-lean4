import Mathlib.Analysis.Complex.ExponentialBounds
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.PackageProofs.PathEstimates.Construction.TowerCompare
import Hilbert16.PackageProofs.PathEstimates.Construction.CxCapAux
noncomputable section

namespace Hilbert16.PackageProofs.PathEstimates

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J : ℕ} {V : ControlledPathVariations X J} {S : ℕ}

theorem exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h := Real.exp_one_lt_d9
  have h2 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2)]

/-- The threshold making the child's rate negligible against the cap value. -/
theorem eventually_cap_threshold (W C : ℝ) (P : ℕ) :
    ∃ T₀ : ℝ, ∀ f, T₀ ≤ f → 32 * W * (C * f * plog P f) ≤ Real.exp (3 / 4 * f) := by
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (eventually_poly_le_exp (32 * |W| * |C| * 2 ^ (P + 1)) (P + 1))
  refine ⟨max (4 / 3 * t₀) 1, fun f hf => ?_⟩
  have hf1 : 1 ≤ f := (le_max_right _ _).trans hf
  have ht : t₀ ≤ 3 / 4 * f := by have := le_max_left (4 / 3 * t₀) 1; linarith
  have h := ht₀ (3 / 4 * f) ht
  have h1 := mul_plog_le hf1 P
  have h2 : (1 + f) ^ (P + 1) ≤ 2 ^ (P + 1) * (1 + 3 / 4 * f) ^ (P + 1) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have hpl := plog_nonneg hf1 P
  have e1 : 32 * W * (C * f * plog P f) ≤ 32 * |W| * |C| * (f * plog P f) := by
    have : 32 * W * (C * f * plog P f) = 32 * (W * C) * (f * plog P f) := by ring
    rw [this]
    have : W * C ≤ |W| * |C| := by rw [← abs_mul]; exact le_abs_self _
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ f) hpl]
  have e2 : 32 * |W| * |C| * (f * plog P f) ≤ 32 * |W| * |C| * (2 ^ (P + 1) * (1 + 3 / 4 * f) ^ (P + 1)) :=
    mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
  linarith

end Hilbert16.PackageProofs.PathEstimates
