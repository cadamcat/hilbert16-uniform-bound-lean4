import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.AtomSpanDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Atoms
import Hilbert16.Blueprint.Controls
/-! # Sums of atomic quantities -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The sum of two atomic quantities is atomic.
Proof sketch: concatenate the atom families (`Fin.append`, `Fin.sum_univ_add`), take the larger threshold, the smaller decay and the
sum of the constants; triangle inequality. -/
theorem isAtomic_add {a : ℕ} {d : ℕ} {r θ₀ s₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    {f g : ℝ → ℂ → ℂ → ComplexSpace a → ℂ} (hf : IsAtomic d r θ₀ s₀ α₀ room upper f)
    (hg : IsAtomic d r θ₀ s₀ α₀ room upper g) :
    IsAtomic d r θ₀ s₀ α₀ room upper (fun R q Q w => f R q Q w + g R q Q w) := by
  unfold IsAtomic at hf hg
  obtain ⟨n₁, A₁, T₁, c₁, C₁, hc₁, hC₁, h₁⟩ := hf
  obtain ⟨n₂, A₂, T₂, c₂, C₂, hc₂, hC₂, h₂⟩ := hg
  refine ⟨n₁ + n₂, Fin.append A₁ A₂, max T₁ T₂, min c₁ c₂, C₁ + C₂,
      lt_min hc₁ hc₂, add_pos hC₁ hC₂, ?_⟩
  intro q Q hroom hQ w hw R hQR hRQ hq
  have hQ₁ : T₁ < ‖Q‖ := lt_of_le_of_lt (le_max_left T₁ T₂) hQ
  have hQ₂ : T₂ < ‖Q‖ := lt_of_le_of_lt (le_max_right T₁ T₂) hQ
  have hb₁ := h₁ q Q hroom hQ₁ w hw R hQR hRQ hq
  have hb₂ := h₂ q Q hroom hQ₂ w hw R hQR hRQ hq
  have hsum :
      (∑ k : Fin (n₁ + n₂), (Fin.append A₁ A₂ k).value R q Q w) =
        (∑ i : Fin n₁, (A₁ i).value R q Q w) + ∑ j : Fin n₂, (A₂ j).value R q Q w := by
    rw [Fin.sum_univ_add]
    refine congr_arg₂ (fun x y : ℂ => x + y) ?_ ?_
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.append_left]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.append_right]
  have hsplit :
      f R q Q w + g R q Q w -
          ((∑ i : Fin n₁, (A₁ i).value R q Q w) + ∑ j : Fin n₂, (A₂ j).value R q Q w) =
        (f R q Q w - ∑ i : Fin n₁, (A₁ i).value R q Q w) +
          (g R q Q w - ∑ j : Fin n₂, (A₂ j).value R q Q w) := by
    rw [sub_eq_add_neg, neg_add, add_add_add_comm, ← sub_eq_add_neg, ← sub_eq_add_neg]
  rw [hsum, hsplit]
  have hexp₁ : Real.exp (-(c₁ * ‖Q‖)) ≤ Real.exp (-(min c₁ c₂ * ‖Q‖)) :=
    Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) (norm_nonneg Q)))
  have hexp₂ : Real.exp (-(c₂ * ‖Q‖)) ≤ Real.exp (-(min c₁ c₂ * ‖Q‖)) :=
    Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) (norm_nonneg Q)))
  have term₁ : C₁ * Real.exp (-(c₁ * ‖Q‖)) ≤ C₁ * Real.exp (-(min c₁ c₂ * ‖Q‖)) :=
    mul_le_mul_of_nonneg_left hexp₁ (le_of_lt hC₁)
  have term₂ : C₂ * Real.exp (-(c₂ * ‖Q‖)) ≤ C₂ * Real.exp (-(min c₁ c₂ * ‖Q‖)) :=
    mul_le_mul_of_nonneg_left hexp₂ (le_of_lt hC₂)
  calc
    ‖(f R q Q w - ∑ i : Fin n₁, (A₁ i).value R q Q w) +
        (g R q Q w - ∑ j : Fin n₂, (A₂ j).value R q Q w)‖
      ≤ ‖f R q Q w - ∑ i : Fin n₁, (A₁ i).value R q Q w‖ +
          ‖g R q Q w - ∑ j : Fin n₂, (A₂ j).value R q Q w‖ :=
        norm_add_le _ _
    _ ≤ C₁ * Real.exp (-(c₁ * ‖Q‖)) + C₂ * Real.exp (-(c₂ * ‖Q‖)) :=
        add_le_add hb₁ hb₂
    _ ≤ C₁ * Real.exp (-(min c₁ c₂ * ‖Q‖)) + C₂ * Real.exp (-(min c₁ c₂ * ‖Q‖)) :=
        add_le_add term₁ term₂
    _ = (C₁ + C₂) * Real.exp (-(min c₁ c₂ * ‖Q‖)) :=
        (add_mul C₁ C₂ (Real.exp (-(min c₁ c₂ * ‖Q‖)))).symm

end Hilbert16.AdditiveB
