import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Evaluation
import Hilbert16.OrdinaryPacketPackages.Affine.Jets
/-!
# Growth of combinations of jets on the band proper

A fixed combination of quantities of logarithmic size at most `B` has
logarithmic size at most `B` plus the logarithm of the total coefficient. On the
band proper, once every reference logarithm exceeds a threshold fixed by the
geometry constant, the real part of the current scale is at least one, so such
additive constants are absorbed by the growth constant.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

theorem logPlusNorm_le_of_norm_le {x : ℂ} {B : ℝ} (hB : 0 ≤ B) (h : ‖x‖ ≤ Real.exp B) :
    logPlusNorm x ≤ B := by
  unfold logPlusNorm
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
  exact max_le (Real.one_le_exp hB) h

theorem norm_le_exp_of_logPlusNorm_le {x : ℂ} {B : ℝ} (h : logPlusNorm x ≤ B) :
    ‖x‖ ≤ Real.exp B := by
  unfold logPlusNorm at h
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)] at h
  exact (le_max_right _ _).trans h

/-- Logarithmic size of a finite combination. -/
theorem logPlusNorm_sum_le {ι : Type} (s : Finset ι) (c : ι → ℂ) (x : ι → ℂ) {B : ℝ}
    (hB : 0 ≤ B) (hx : ∀ i ∈ s, c i ≠ 0 → logPlusNorm (x i) ≤ B) :
    logPlusNorm (∑ i ∈ s, c i * x i) ≤ Real.log (max 1 (∑ i ∈ s, ‖c i‖)) + B := by
  have hS : 0 < max 1 (∑ i ∈ s, ‖c i‖) := lt_max_of_lt_left one_pos
  apply logPlusNorm_le_of_norm_le (add_nonneg (Real.log_nonneg (le_max_left _ _)) hB)
  rw [Real.exp_add, Real.exp_log hS]
  calc ‖∑ i ∈ s, c i * x i‖ ≤ ∑ i ∈ s, ‖c i‖ * Real.exp B := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        rw [norm_mul]
        by_cases hc : c i = 0
        · simp [hc]
        · exact mul_le_mul_of_nonneg_left (norm_le_exp_of_logPlusNorm_le (hx i hi hc))
            (norm_nonneg _)
    _ = (∑ i ∈ s, ‖c i‖) * Real.exp B := (Finset.sum_mul _ _ _).symm
    _ ≤ max 1 (∑ i ∈ s, ‖c i‖) * Real.exp B :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos B).le

/-- An exponential dominates a fixed multiple of a bounded power. -/
theorem mul_rpow_le_exp {K x p : ℝ} (hK : 0 < K) (hp0 : 0 ≤ p) (hp : p ≤ 4)
    (hx : max 1 (720 * K) ≤ x) : K * Real.rpow x (p + 1) ≤ Real.exp x := by
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hxK : 720 * K ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 ≤ x := by linarith
  have hpow : Real.rpow x (p + 1) ≤ x ^ 5 := by
    have h := Real.rpow_le_rpow_of_exponent_le hx1 (show p + 1 ≤ (5 : ℝ) by linarith)
    simpa [Real.rpow_natCast] using h
  have hexp := Real.pow_div_factorial_le_exp x hx0 6
  have h720 : ((6 : ℕ).factorial : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [h720] at hexp
  have hx5 : 0 ≤ x ^ 5 := pow_nonneg hx0 5
  calc K * Real.rpow x (p + 1) ≤ K * x ^ 5 := mul_le_mul_of_nonneg_left hpow hK.le
    _ ≤ x ^ 6 / 720 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 720)]
        have : x ^ 6 = x * x ^ 5 := by ring
        rw [this]
        nlinarith
    _ ≤ Real.exp x := hexp

variable {m k : ℕ} {F : FlagSignature m k}

/-- On the band proper the real part of the current scale is at least one once
its reference logarithm exceeds a threshold fixed by the geometry constant. -/
theorem one_le_scale_re {P : FreePath F} (G : AngularGeometry P) {sign : Bool} {j : Fin m}
    {z : ℂ} (hz : z ∈ (G.room sign j).belowSide) {K : ℝ} (hK : G.constant ≤ K)
    (hlog : max 1 (720 * K) ≤ P.referenceLog j z.re) :
    1 ≤ ((G.determination sign j).scale j z).re := by
  have hbuf := G.inward_buffer sign j z hz.1 hz.2
  have hlater : 0 ≤ ∑ i ∈ Finset.univ.filter (j < ·), ((G.determination sign j).scale i z).re := by
    refine Finset.sum_nonneg fun i hi => ?_
    have hji : j ≤ i := le_of_lt (Finset.mem_filter.mp hi).2
    refine le_trans ?_ (G.retained_buffer sign j i z hji hz.1)
    exact div_nonneg (Real.exp_pos _).le (pow_nonneg (by
      have := G.reference_positive sign j i z.re (by
        have := hz.1.1; exact this)
      linarith) _)
  have hc := G.constant_positive
  have hx := hlog
  have hratio : 1 ≤ P.scale j z.re / (G.constant * Real.rpow (P.referenceLog j z.re)
      (G.sidePower + 1)) := by
    have hpos : 0 < G.constant * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1) := by
      have h0 : 0 < P.referenceLog j z.re := by
        have := le_max_left 1 (720 * K); linarith
      exact mul_pos hc (Real.rpow_pos_of_pos h0 _)
    rw [one_le_div hpos]
    have hK' : max 1 (720 * G.constant) ≤ P.referenceLog j z.re :=
      (max_le_max le_rfl (by linarith)).trans hlog
    exact mul_rpow_le_exp hc (by linarith [G.sidePower_lower]) G.sidePower_upper hK'
  have hw := G.sideWeight_positive
  nlinarith [mul_nonneg hw.le hlater]

theorem exceptional_nonneg (P : FreePath F) (i : Fin m) : 0 ≤ P.exceptional i := by
  unfold FreePath.exceptional
  split
  · norm_num
  · rename_i x hx
    have := P.uncapped_positive i x hx
    exact Real.log_nonneg (by linarith)

theorem enteringExceptional_nonneg (P : FreePath F) (j : Fin m) :
    0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split
  · exact exceptional_nonneg P _
  · exact le_rfl

/-- Add a common floor on every reference logarithm to a threshold. -/
def withLogFloor (H : RateThreshold m) (X : ℝ) : RateThreshold m :=
  ⟨H.comparisons ++ (List.finRange m).map fun j => (RateExpression.logarithm j, X)⟩

theorem withLogFloor_ready {H : RateThreshold m} {X : ℝ} {P : FreePath F} {u : ℝ}
    (h : (withLogFloor H X).Ready P u) : H.Ready P u ∧ ∀ j, X ≤ P.referenceLog j u := by
  refine ⟨fun e he => h e (List.mem_append_left _ he), fun j => ?_⟩
  exact h (RateExpression.logarithm j, X)
    (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))

theorem withLogFloor_expressions {H H' : RateThreshold m} {X : ℝ}
    (hH : ∀ e ∈ H.comparisons, ∃ t ∈ H'.comparisons, e.1 = t.1)
    (hlog : ∀ j : Fin m, ∃ t ∈ H'.comparisons, t.1 = .logarithm j) :
    ∀ e ∈ (withLogFloor H X).comparisons, ∃ t ∈ H'.comparisons, e.1 = t.1 := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact hH e he
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
    obtain ⟨t, ht, hte⟩ := hlog j
    exact ⟨t, ht, hte.symm⟩

/-- A growth bound for an expanded jet, absorbed into the band growth. -/
theorem logPlusNorm_expand_le {n : ℕ} (L : Space n ≃L[ℝ] Space n)
    (J : List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) {K s e S : ℝ}
    (hK : 0 < K) (hs : 1 ≤ s) (he : 0 ≤ e)
    (hS : max 1 (∑ σ : Fin word.length → ComplexDerivativeSlot (n + k),
      ‖(wordCoeff L word (List.ofFn σ) : ℂ)‖) ≤ S)
    (hJ : ∀ σ : Fin word.length → ComplexDerivativeSlot (n + k),
      wordCoeff L word (List.ofFn σ) ≠ 0 → logPlusNorm (J (List.ofFn σ) z) ≤ K * s + K * e) :
    logPlusNorm (expandJet L J word z) ≤ (K + Real.log S) * s + (K + Real.log S) * e := by
  have hB : 0 ≤ K * s + K * e := by positivity
  have h := logPlusNorm_sum_le Finset.univ (fun σ => (wordCoeff L word (List.ofFn σ) : ℂ))
    (fun σ => J (List.ofFn σ) z) hB (fun σ _ hc => hJ σ (by exact_mod_cast hc))
  have hS1 : 1 ≤ S := (le_max_left _ _).trans hS
  have hlogS : Real.log (max 1 _) ≤ Real.log S :=
    Real.log_le_log (lt_max_of_lt_left one_pos) hS
  have hlog0 : 0 ≤ Real.log S := Real.log_nonneg hS1
  calc logPlusNorm (expandJet L J word z) ≤ Real.log S + (K * s + K * e) :=
        h.trans (by linarith)
    _ ≤ (K + Real.log S) * s + (K + Real.log S) * e := by nlinarith

end Hilbert16.OrdinaryPacketPackages
