import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.RegularSubdivision.Box.BoxRecursion
/-! # Selecting the first large state jet -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.Blueprint

/-- Any thresholds with total less than one detect a first large jet.
All preceding jets are strictly below their own thresholds.
Source: 09-subdivision.tex:355–363. -/
theorem exists_first_large_jet_reg {m : ℕ} {L : ℝ} (ε v : ℕ → ℝ)
    (hL : 0 < L) (hε : ∑ j ∈ Finset.range (m + 1), ε j < 1)
    (hjets : L ≤ ∑ j ∈ Finset.range (m + 1), v j) :
    ∃ i : ℕ, i ≤ m ∧ ε i * L ≤ v i ∧ ∀ j < i, v j < ε j * L := by
  have hex : ∃ i : ℕ, i ≤ m ∧ ε i * L ≤ v i := by
    by_contra hn
    push Not at hn
    have hsum : ∑ j ∈ Finset.range (m + 1), v j <
        ∑ j ∈ Finset.range (m + 1), ε j * L := by
      apply Finset.sum_lt_sum
      · intro j hj
        exact (hn j (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj)).le
      · exact ⟨0, by simp, hn 0 (Nat.zero_le _)⟩
    rw [← Finset.sum_mul] at hsum
    nlinarith
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  intro j hj
  by_contra! h
  exact (not_le_of_gt hj) (Nat.find_min' hex ⟨hj.le.trans (Nat.find_spec hex).1, h⟩)

/-- Positive thresholds can be decreased independently while keeping the
sum strictly below one. Source: 09-subdivision.tex:355–363,533–541. -/
theorem exists_small_jet_thresholds_reg (m : ℕ) (cap : ℕ → ℝ)
    (hcap : ∀ j ≤ m, 0 < cap j) :
    ∃ ε : ℕ → ℝ, (∀ j ≤ m, 0 < ε j ∧ ε j < cap j) ∧
      ∑ j ∈ Finset.range (m + 1), ε j < 1 := by
  let ε : ℕ → ℝ := fun j => min (cap j / 2) (1 / (2 * (m + 1 : ℝ)))
  have hden : 0 < 2 * (m + 1 : ℝ) := by positivity
  refine ⟨ε, ?_, ?_⟩
  · intro j hj
    exact ⟨lt_min (half_pos (hcap j hj)) (div_pos zero_lt_one hden),
      (min_le_left _ _).trans_lt (half_lt_self (hcap j hj))⟩
  · have hsum : ∑ j ∈ Finset.range (m + 1), ε j ≤
        ∑ _j ∈ Finset.range (m + 1), (1 / (2 * (m + 1 : ℝ))) :=
      Finset.sum_le_sum (fun _ _ => min_le_right _ _)
    have hn : (m + 1 : ℝ) ≠ 0 := by positivity
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have heq : (m + 1 : ℝ) * (1 / (2 * (m + 1 : ℝ))) = 1 / 2 := by
      field_simp
    simp only [Nat.cast_add, Nat.cast_one] at hsum
    rw [heq] at hsum
    exact hsum.trans_lt (by norm_num)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The actual finite-jet lower bound of a box supplies the selected index
without assuming a particular rational representation of its extension.
Source: 09-subdivision.tex:355–363. -/
theorem UniformBoxForm.exists_selected_index_reg {P : ScalarIdentityPiece A}
    (B : UniformBoxForm P) (ε : ℕ → ℝ)
    (hε : ∑ j ∈ Finset.range (B.order + 1), ε j < 1)
    {x : Space (a + 2)} (hx : x ∈ P.region) :
    ∃ i : ℕ, i ≤ B.order ∧
      ε i * B.scale (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 ≤
        ‖iteratedDeriv i (B.extension (fun j => x (Fin.castAdd 2 j))
          (P.coordinate x).1) ((P.coordinate x).2 : ℂ)‖ ∧
      ∀ j < i,
        ‖iteratedDeriv j (B.extension (fun k => x (Fin.castAdd 2 k))
          (P.coordinate x).1) ((P.coordinate x).2 : ℂ)‖ <
            ε j * B.scale (fun k => x (Fin.castAdd 2 k)) (P.coordinate x).1 :=
  exists_first_large_jet_reg ε _ (B.scale_positive x hx) hε (B.estimates x hx).2.2

/-- At order zero the selected margin is an actual lower bound for the
original scalar field. Source: 09-subdivision.tex:365–366. -/
theorem UniformBoxForm.scalar_lower_bound_of_order_zero_reg {P : ScalarIdentityPiece A}
    (B : UniformBoxForm P) (horder : B.order = 0)
    {x : Space (a + 2)} (hx : x ∈ P.region) :
    B.scale (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 ≤
      |P.scalar (fun j => x (Fin.castAdd 2 j)) (P.coordinate x)| := by
  have h := (B.estimates x hx).2.2
  simpa only [horder, zero_add, Finset.sum_range_one, iteratedDeriv_zero,
    B.actual x hx, Complex.norm_real, Real.norm_eq_abs] using h

#print axioms exists_first_large_jet_reg
#print axioms exists_small_jet_thresholds_reg
#print axioms UniformBoxForm.exists_selected_index_reg
#print axioms UniformBoxForm.scalar_lower_bound_of_order_zero_reg

end Hilbert16.ScalarSubdivision
