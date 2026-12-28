import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BranchReplay
import Hilbert16.EliminationNumerics.Blocks
/-! # The branch replay from eventual hypotheses

The root replay needs its center at every index. Hypotheses that hold from
some index on are completed by the trivial equation `v = 0` with the root
`0` before that index, where every requirement holds with constant one.
The exponents and the needed accuracy are still those fixed by the width
and the powers alone, before the equations and before the starting index.
Source: `05-elimination.tex:475–571`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationNumerics

/-- A lifted root is `C^k`-close to the center root to any accuracy, from
hypotheses that hold eventually. -/
theorem branch_replay_eventually (n p k a : ℕ) (d : ℕ → ℕ) (r : NumericalWidth) :
    ∃ (sourceExponent : ℕ) (derivativeExponent : ℕ → ℕ) (neededAccuracy : ℕ → ℕ),
    ∀ (α : ℕ → Space n) (E₀ E₁ : ℕ → Space (n + p) → Space p)
      (dom₀ dom₁ : ℕ → Set (Space (n + p))) (root₀ root₁ : ℕ → Space n → Space p)
      {s C L ε : ℝ} (T₀ : ℕ), 0 < s → 0 < C → 0 ≤ L → 0 < ε →
      (∀ᶠ q in atTop,
        IsOpen (dom₀ q) ∧ IsOpen (dom₁ q) ∧
        AnalyticOnNhd ℝ (E₀ q) (dom₀ q) ∧ AnalyticOnNhd ℝ (E₁ q) (dom₁ q) ∧
        ball (Fin.append (α q) (root₀ q (α q))) (s * r.value q ^ a) ⊆ dom₀ q ∩ dom₁ q ∧
        AnalyticOnNhd ℝ (root₀ q) (ball (α q) (s * r.value q ^ a)) ∧
        (∀ x ∈ ball (α q) (s * r.value q ^ a), E₀ q (Fin.append x (root₀ q x)) = 0 ∧
          ‖root₀ q x - root₀ q (α q)‖ ≤ L * ‖x - α q‖) ∧
        (∀ x ∈ ball (α q) (s * r.value q ^ a), ∃ e : Space p ≃L[ℝ] Space p,
          fderiv ℝ (fun v => E₀ q (Fin.append x v)) (root₀ q x) = e.toContinuousLinearMap ∧
          ‖e.symm.toContinuousLinearMap‖ ≤ C) ∧
        (∀ j, 1 ≤ j → j ≤ max k 2 + 1 →
          ∀ z ∈ ball (Fin.append (α q) (root₀ q (α q))) (s * r.value q ^ a),
            ‖iteratedFDeriv ℝ j (E₀ q) z‖ ≤ C) ∧
        (∀ j, 1 ≤ j → j ≤ max k 2 + 1 → ∀ x ∈ ball (α q) (s * r.value q ^ a),
          ‖iteratedFDeriv ℝ j (root₀ q) x‖ ≤ C * (r.value q ^ d j)⁻¹) ∧
        (∀ j, j ≤ max k 2 + 1 →
          ∀ z ∈ ball (Fin.append (α q) (root₀ q (α q))) (s * r.value q ^ a),
            ‖iteratedFDeriv ℝ j (fun y => E₁ q y - E₀ q y) z‖ ≤ C * r.value q ^ T₀) ∧
        (∀ x ∈ ball (α q) (s * r.value q ^ a),
          E₁ q (Fin.append x (root₁ q x)) = 0 ∧
          ∀ v, ‖v - root₀ q (α q)‖ ≤ ε → E₁ q (Fin.append x v) = 0 → v = root₁ q x)) →
      ∀ accuracy, neededAccuracy accuracy ≤ T₀ →
        ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ q in atTop,
          ∀ x ∈ ball (α q) (c * r.value q ^ sourceExponent),
            (∀ j ≤ k, ‖iteratedFDeriv ℝ j (fun y => root₁ q y - root₀ q y) x‖ ≤
              K * r.value q ^ accuracy) ∧
            (∀ j, 1 ≤ j → j ≤ k → ‖iteratedFDeriv ℝ j (root₁ q) x‖ ≤
              K * (r.value q ^ derivativeExponent j)⁻¹) := by
  obtain ⟨sE, dE, needed, h⟩ := branch_replay n p k a d r
  refine ⟨sE, dE, needed, ?_⟩
  intro α E₀ E₁ dom₀ dom₁ root₀ root₁ s C L ε T₀ hs hC hL hε ev acc hacc
  obtain ⟨q₀, hq₀⟩ := Filter.eventually_atTop.1 ev
  classical
  set C' : ℝ := max C 1 with hC'
  have hCC' : C ≤ C' := le_max_left _ _
  have h1C' : 1 ≤ C' := le_max_right _ _
  have rpos := r.positive
  let U : Space (n + p) → Space p := unkProj n p
  have Uapp : ∀ x v, U (Fin.append x v) = v := fun x v => by
    simp only [U, unkProj_apply, unknownBlock_append]
  let α' : ℕ → Space n := fun q => if q₀ ≤ q then α q else 0
  let E₀' : ℕ → Space (n + p) → Space p := fun q => if q₀ ≤ q then E₀ q else U
  let E₁' : ℕ → Space (n + p) → Space p := fun q => if q₀ ≤ q then E₁ q else U
  let dom₀' : ℕ → Set (Space (n + p)) := fun q => if q₀ ≤ q then dom₀ q else univ
  let dom₁' : ℕ → Set (Space (n + p)) := fun q => if q₀ ≤ q then dom₁ q else univ
  let root₀' : ℕ → Space n → Space p := fun q => if q₀ ≤ q then root₀ q else fun _ => 0
  let root₁' : ℕ → Space n → Space p := fun q => if q₀ ≤ q then root₁ q else fun _ => 0
  have Uana : AnalyticOnNhd ℝ U univ := fun z _ => (unkProj n p).analyticAt z
  have Ujets : ∀ j, 1 ≤ j → ∀ z, ‖iteratedFDeriv ℝ j U z‖ ≤ C' := fun j hj z =>
    ((norm_iteratedFDeriv_clm_le (unkProj n p) z hj).trans norm_unkProj_le).trans h1C'
  have zero_jets : ∀ (f : Space n → Space p) (hf : f = fun _ => 0) (j : ℕ) (x : Space n),
      1 ≤ j → ‖iteratedFDeriv ℝ j f x‖ = 0 := by
    intro f hf j x hj
    rw [hf, iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]
  have Uslice : ∀ x : Space n, (fun v => U (Fin.append x v)) = id := fun x => by
    funext v
    exact Uapp x v
  obtain ⟨c, K, hc, hK, ev'⟩ := h α' E₀' E₁' dom₀' dom₁' root₀' root₁' T₀ hs
    (lt_of_lt_of_le one_pos h1C') hL hε
    (fun q => by
      by_cases hq : q₀ ≤ q
      · simp only [dom₀', if_pos hq]; exact (hq₀ q hq).1
      · simp only [dom₀', if_neg hq]; exact isOpen_univ)
    (fun q => by
      by_cases hq : q₀ ≤ q
      · simp only [dom₁', if_pos hq]; exact (hq₀ q hq).2.1
      · simp only [dom₁', if_neg hq]; exact isOpen_univ)
    (fun q => by
      by_cases hq : q₀ ≤ q
      · simp only [E₀', dom₀', if_pos hq]; exact (hq₀ q hq).2.2.1
      · simp only [E₀', dom₀', if_neg hq]; exact Uana)
    (fun q => by
      by_cases hq : q₀ ≤ q
      · simp only [E₁', dom₁', if_pos hq]; exact (hq₀ q hq).2.2.2.1
      · simp only [E₁', dom₁', if_neg hq]; exact Uana)
    (fun q => by
      by_cases hq : q₀ ≤ q
      · simp only [α', root₀', dom₀', dom₁', if_pos hq]; exact (hq₀ q hq).2.2.2.2.1
      · simp only [α', root₀', dom₀', dom₁', if_neg hq]
        exact fun _ _ => ⟨mem_univ _, mem_univ _⟩)
    (fun q => by
      by_cases hq : q₀ ≤ q
      · simp only [α', root₀', if_pos hq]; exact (hq₀ q hq).2.2.2.2.2.1
      · simp only [α', root₀', if_neg hq]; exact fun _ _ => analyticAt_const)
    (fun q x hx => by
      by_cases hq : q₀ ≤ q
      · simp only [α', E₀', root₀', if_pos hq] at hx ⊢
        exact (hq₀ q hq).2.2.2.2.2.2.1 x hx
      · simp only [α', E₀', root₀', if_neg hq, sub_self, norm_zero] at hx ⊢
        exact ⟨Uapp x 0, mul_nonneg hL (norm_nonneg _)⟩)
    (fun q x hx => by
      by_cases hq : q₀ ≤ q
      · simp only [α', E₀', root₀', if_pos hq] at hx ⊢
        obtain ⟨e, he, hb⟩ := (hq₀ q hq).2.2.2.2.2.2.2.1 x hx
        exact ⟨e, he, hb.trans hCC'⟩
      · simp only [α', E₀', root₀', if_neg hq] at hx ⊢
        refine ⟨ContinuousLinearEquiv.refl ℝ (Space p), ?_, ?_⟩
        · rw [Uslice x, fderiv_id]
          rfl
        · exact (ContinuousLinearMap.norm_id_le).trans h1C')
    (fun q j hj1 hj z hz => by
      by_cases hq : q₀ ≤ q
      · simp only [α', E₀', root₀', if_pos hq] at hz ⊢
        exact ((hq₀ q hq).2.2.2.2.2.2.2.2.1 j hj1 hj z hz).trans hCC'
      · simp only [α', E₀', root₀', if_neg hq] at hz ⊢
        exact Ujets j hj1 z)
    (fun q j hj1 hj x hx => by
      have p0 : 0 ≤ (r.value q ^ d j)⁻¹ := inv_nonneg.2 (pow_nonneg (rpos q).le _)
      by_cases hq : q₀ ≤ q
      · simp only [α', root₀', if_pos hq] at hx ⊢
        exact ((hq₀ q hq).2.2.2.2.2.2.2.2.2.1 j hj1 hj x hx).trans
          (mul_le_mul_of_nonneg_right hCC' p0)
      · simp only [α', root₀', if_neg hq] at hx ⊢
        rw [zero_jets _ rfl j x hj1]
        exact mul_nonneg (by linarith) p0)
    (fun q j hj z hz => by
      have p0 : 0 ≤ r.value q ^ T₀ := pow_nonneg (rpos q).le _
      by_cases hq : q₀ ≤ q
      · simp only [α', E₀', E₁', root₀', if_pos hq] at hz ⊢
        exact ((hq₀ q hq).2.2.2.2.2.2.2.2.2.2.1 j hj z hz).trans
          (mul_le_mul_of_nonneg_right hCC' p0)
      · simp only [α', E₀', E₁', root₀', if_neg hq] at hz ⊢
        have zero : (fun y => U y - U y) = fun _ => (0 : Space p) := by
          funext y
          exact sub_self _
        rw [zero, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
        exact mul_nonneg (by linarith) p0)
    (Eventually.of_forall fun q x hx => by
      by_cases hq : q₀ ≤ q
      · simp only [α', E₁', root₀', root₁', if_pos hq] at hx ⊢
        exact (hq₀ q hq).2.2.2.2.2.2.2.2.2.2.2 x hx
      · simp only [α', E₁', root₀', root₁', if_neg hq] at hx ⊢
        refine ⟨Uapp x 0, fun v _ hv => ?_⟩
        rw [Uapp x v] at hv
        exact hv)
    acc hacc
  refine ⟨c, K, hc, hK, ?_⟩
  filter_upwards [ev', Filter.eventually_ge_atTop q₀] with q hq hq0
  simp only [α', root₀', root₁', if_pos hq0] at hq
  exact hq

#print axioms branch_replay_eventually

end Hilbert16.CleanRoom
