import Mathlib.Analysis.Calculus.ContDiff.Comp
/-! # A finite chain rule bound linear in the outer error -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

/-- Only the inner derivatives of positive order enter the
coefficient of the outer bound.
Source: `05-elimination.tex:264–281,307–332,383–386`. -/
theorem scheduled_compose_jets
    {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (order : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    ∃ M : ℝ, 0 < M ∧ ∀ (C : ℝ), 0 ≤ C → ∀ (f : E → V) (g : V → W) (x : E),
      ContDiffAt ℝ order f x → ContDiffAt ℝ order g (f x) →
      (∀ j, 1 ≤ j → j ≤ order → ‖iteratedFDeriv ℝ j f x‖ ≤ D) →
      (∀ j, 1 ≤ j → j ≤ order → ‖iteratedFDeriv ℝ j g (f x)‖ ≤ C) →
      ∀ j, 1 ≤ j → j ≤ order → ‖iteratedFDeriv ℝ j (g ∘ f) x‖ ≤ M * C := by
  let count : ℝ := ∑ j ∈ Finset.range (order + 1), (Fintype.card (OrderedFinpartition j) : ℝ)
  have nonneg : 0 ≤ count := Finset.sum_nonneg fun _ _ => by positivity
  have D₀ := zero_le_one.trans hD
  refine ⟨count * D ^ order + 1, by positivity, fun C hC f g x smooth outer first second j h₁ hj => ?_⟩
  let term (c : OrderedFinpartition j) := c.compAlongOrderedFinpartition
    (iteratedFDeriv ℝ c.length g (f x)) (fun i => iteratedFDeriv ℝ (c.partSize i) f x)
  rw [iteratedFDeriv_comp outer smooth (by exact_mod_cast hj)]
  change ‖∑ c : OrderedFinpartition j, term c‖ ≤ _
  calc
    _ ≤ ∑ c : OrderedFinpartition j, ‖term c‖ := norm_sum_le _ _
    _ ≤ ∑ _ : OrderedFinpartition j, C * D ^ order := by
      apply Finset.sum_le_sum
      intro c _
      have product : (∏ i : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize i) f x‖) ≤ D ^ order := by
        calc
          _ ≤ ∏ _ : Fin c.length, D := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
            (fun i _ => first _ (c.partSize_pos i) ((c.partSize_le i).trans hj))
          _ = D ^ c.length := by simp
          _ ≤ _ := pow_le_pow_right₀ hD (c.length_le.trans hj)
      exact (c.norm_compAlongOrderedFinpartition_le _ _).trans
        (mul_le_mul (second _ (c.length_pos h₁) (c.length_le.trans hj)) product (by positivity) hC)
    _ = (Fintype.card (OrderedFinpartition j) : ℝ) * (C * D ^ order) := by simp [nsmul_eq_mul]
    _ ≤ count * (C * D ^ order) := by
      have count_le := Finset.single_le_sum (f := fun i => (Fintype.card (OrderedFinpartition i) : ℝ))
        (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      exact mul_le_mul_of_nonneg_right count_le (mul_nonneg hC (pow_nonneg D₀ _))
    _ ≤ (count * D ^ order + 1) * C := by
      rw [add_mul, one_mul, mul_comm C, ← mul_assoc]
      exact le_add_of_nonneg_right hC

#print axioms scheduled_compose_jets

end Hilbert16.CleanRoom
