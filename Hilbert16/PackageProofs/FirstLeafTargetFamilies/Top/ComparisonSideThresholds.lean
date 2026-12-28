import Mathlib.Analysis.SpecialFunctions.Exp
import Hilbert16.Blueprint.PacketTests
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonSideEstimate
/-!
# Finite logarithm and gap thresholds for side decay

Source: 02-flags.tex:581–597,672–690; 03-separation.tex:1080–1092.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Side
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {P : FreePath F}

theorem ec_poly_exp_neg_tendsto (N : ℕ) :
    Tendsto (fun t : ℝ => t * (1 + Real.log t) ^ N * Real.exp (-t)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (N + 1))
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have : 0 ≤ Real.log t := Real.log_nonneg ht
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hlog : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hpos : (0 : ℝ) ≤ 1 + Real.log t := by
      have : 0 ≤ Real.log t := Real.log_nonneg ht
      linarith
    have hle : 1 + Real.log t ≤ t := by linarith
    have hpow : (1 + Real.log t) ^ N ≤ t ^ N := pow_le_pow_left₀ hpos hle N
    have hexp : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
    calc t * (1 + Real.log t) ^ N * Real.exp (-t)
        = t * ((1 + Real.log t) ^ N * Real.exp (-t)) := by ring
      _ ≤ t * (t ^ N * Real.exp (-t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hexp) (by linarith)
      _ = t ^ (N + 1) * Real.exp (-t) := by rw [← mul_assoc, pow_succ']

theorem ec_log_poly_over_tendsto (N : ℕ) :
    Tendsto (fun t : ℝ => (1 + Real.log t) ^ N / t) atTop (𝓝 0) := by
  have haux : Tendsto (fun s : ℝ => (1 + s) ^ N * Real.exp (-s)) atTop (𝓝 0) := by
    have hg : Tendsto (fun s : ℝ => (2 : ℝ) ^ N * (s ^ N * Real.exp (-s))) atTop (𝓝 0) := by
      simpa [mul_zero] using
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).const_mul ((2 : ℝ) ^ N)
    refine squeeze_zero' ?_ ?_ hg
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
      positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
      have h1 : 1 + s ≤ 2 * s := by linarith
      have hpow : (1 + s) ^ N ≤ (2 * s) ^ N := pow_le_pow_left₀ (by linarith) h1 N
      calc (1 + s) ^ N * Real.exp (-s)
          ≤ (2 * s) ^ N * Real.exp (-s) :=
            mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
        _ = (2 : ℝ) ^ N * (s ^ N * Real.exp (-s)) := by rw [mul_pow]; ring
  have hcomp := haux.comp Real.tendsto_log_atTop
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp [Function.comp_apply, Real.exp_neg, Real.exp_log ht, div_eq_mul_inv]

def allGaps (m : ℕ) (g : ℝ) : List (RateExpression m × ℝ) :=
  (List.finRange m).flatMap fun a =>
    (List.finRange m).filterMap fun b =>
      if a < b then some (.add (.logarithm a) (.mul (.constant (-1)) (.logarithm b)), g) else none

theorem mem_allGaps {m : ℕ} {g : ℝ} {a b : Fin m} (hab : a < b) :
    (.add (.logarithm a) (.mul (.constant (-1)) (.logarithm b)), g) ∈ allGaps m g := by
  simp only [allGaps, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  refine ⟨a, ?_⟩
  refine ⟨b, ?_⟩
  simp [hab]

theorem allGaps_spec {m : ℕ} {g : ℝ} {e : RateExpression m × ℝ} (he : e ∈ allGaps m g) :
    ∃ a b : Fin m, a < b ∧ e = (.add (.logarithm a) (.mul (.constant (-1)) (.logarithm b)), g) := by
  simp only [allGaps, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and] at he
  rcases he with ⟨a, b, hb⟩
  split_ifs at hb with hab
  cases hb
  exact ⟨a, b, hab, rfl⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Side
