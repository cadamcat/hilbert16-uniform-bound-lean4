import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Mul
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.BranchRayJets
import Hilbert16.CleanRoom.Calculus.FarPoints
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.FlagPaths.ConstructionDefs
import Hilbert16.FlagPaths.RealGood
import Hilbert16.FlagPaths.Rules
/-! # Segments of far points

Two far points whose free logarithms differ by at most one are joined, in the logarithms, by far points of a
slightly smaller level.
Source: `02-flags.tex:51–71,305–322,467–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths

variable {m k : ℕ} {F : FlagSignature m k}

private theorem convex_tower (j : ℕ) : ConvexOn ℝ univ fun x : ℝ => (Real.exp^[j]) (Real.exp x ^ 2) := by
  induction j with
  | zero =>
    have eq : (fun x : ℝ => (Real.exp^[0]) (Real.exp x ^ 2)) = fun x : ℝ => Real.exp (2 * x) := by
      funext x
      rw [Function.iterate_zero, id, ← Real.exp_nat_mul]
      norm_num
    rw [eq]
    exact convexOn_exp.comp_linearMap (LinearMap.lsmul ℝ ℝ (2 : ℝ))
  | succ j ih =>
    have eq : (fun x : ℝ => (Real.exp^[j + 1]) (Real.exp x ^ 2)) =
        Real.exp ∘ fun x : ℝ => (Real.exp^[j]) (Real.exp x ^ 2) := by
      funext x
      rw [Function.iterate_succ_apply']
      rfl
    rw [eq]
    exact ⟨convex_univ, fun x _ y _ a b ha hb hab =>
      (Real.exp_le_exp.mpr (ih.2 (mem_univ x) (mem_univ y) ha hb hab)).trans
        (convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab)⟩

private theorem tower_nonneg (j : ℕ) (x : ℝ) : 0 ≤ (Real.exp^[j]) (Real.exp x ^ 2) := by
  cases j with
  | zero => exact sq_nonneg _
  | succ j =>
    rw [Function.iterate_succ_apply']
    exact (Real.exp_pos _).le

/-- The logarithmic segment between two near far points stays in a far region.
Source: `02-flags.tex:51–71,305–322`. -/
theorem farFree_segment {T : ℝ} (nonneg : 0 ≤ T) {y₀ y₁ : Space k}
    (far₀ : (fun l => Real.exp (y₀ l)) ∈ farFree F (Real.exp 1 * T))
    (far₁ : (fun l => Real.exp (y₁ l)) ∈ farFree F (Real.exp 1 * T)) (near : ∀ l, |y₁ l - y₀ l| ≤ 1)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (fun l => Real.exp (y₀ l + s * (y₁ l - y₀ l))) ∈ farFree F T := by
  have e1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have less : T ≤ Real.exp 1 * T := le_mul_of_one_le_left nonneg e1
  obtain ⟨-, large₀, gap₀, tower₀, cap₀⟩ := far₀
  obtain ⟨-, large₁, gap₁, tower₁, cap₁⟩ := far₁
  simp only [Real.log_exp] at large₀ gap₀ cap₀ large₁ gap₁ cap₁
  have s0 := hs.1
  have s1 : 0 ≤ 1 - s := by linarith [hs.2]
  have mix {x₀ x₁ c : ℝ} (h₀ : c < x₀) (h₁ : c < x₁) : c < x₀ + s * (x₁ - x₀) := by
    rcases s0.eq_or_lt with rfl | pos
    · linarith
    · nlinarith
  refine ⟨fun l => Real.exp_pos _, fun l => ?_, fun l r next => ?_, fun l t lt dep last => ?_, fun d l c next lead lt => ?_⟩
  · simp only [Real.log_exp]
    exact mix (less.trans_lt (large₀ l)) (less.trans_lt (large₁ l))
  · simp only [Real.log_exp]
    have h := mix (less.trans_lt (gap₀ l r next)) (less.trans_lt (gap₁ l r next))
    linarith
  · have h₀ := tower₀ l t lt dep last
    have h₁ := tower₁ l t lt dep last
    unfold towerX at h₀ h₁ ⊢
    simp only [Real.log_exp] at h₀ h₁ ⊢
    set j := chainLength (F := F) (succNode (F.freeNode l) lt) - 1
    have convex : ConvexOn ℝ univ fun x : ℝ => ((Real.exp^[j]) (Real.exp x ^ 2)) ^ 2 :=
      (convex_tower j).pow (fun x _ => tower_nonneg j x) 2
    have h := convex.2 (mem_univ (y₀ t)) (mem_univ (y₁ t)) s1 s0 (by ring)
    simp only [smul_eq_mul] at h
    rw [show y₀ t + s * (y₁ t - y₀ t) = (1 - s) * y₀ t + s * y₁ t by ring]
    rcases s0.eq_or_lt with rfl | pos
    · linarith
    · nlinarith
  · simp only [Real.log_exp]
    have h₀ := cap₀ d l c next lead lt
    have h₁ := cap₁ d l c next lead lt
    have bound := abs_le.mp (near c)
    have up₀ : Real.exp (y₀ c) ≤ Real.exp 1 * Real.exp (y₀ c + s * (y₁ c - y₀ c)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [hs.2])
    have up₁ : Real.exp (y₁ c) ≤ Real.exp 1 * Real.exp (y₀ c + s * (y₁ c - y₀ c)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [hs.2])
    have e0 : 0 < Real.exp 1 := Real.exp_pos 1
    have a₀ : T * (y₀ l - y₀ c) < Real.exp (y₀ c + s * (y₁ c - y₀ c)) := by
      refine lt_of_mul_lt_mul_left ?_ e0.le
      linarith
    have a₁ : T * (y₁ l - y₁ c) < Real.exp (y₀ c + s * (y₁ c - y₀ c)) := by
      refine lt_of_mul_lt_mul_left ?_ e0.le
      linarith
    rcases s0.eq_or_lt with rfl | pos
    · linarith
    · nlinarith

#print axioms farFree_segment

end Hilbert16.CleanRoom
