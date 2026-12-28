import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! # Finite product bounds for small complex corrections -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open scoped BigOperators

theorem norm_complex_prod_le_two_pow {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 2) : ‖∏ i ∈ s, f i‖ ≤ (2 : ℝ) ^ s.card := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    intro hf
    rw [Finset.prod_insert hi, norm_mul, Finset.card_insert_of_notMem hi, pow_succ]
    calc
      ‖f i‖ * ‖∏ j ∈ s, f j‖ ≤ 2 * (2 : ℝ) ^ s.card :=
        mul_le_mul (hf i (Finset.mem_insert_self _ _))
          (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))) (norm_nonneg _) (by norm_num)
      _ = (2 : ℝ) ^ s.card * 2 := by ring

/-- Bounds for each factor and its logarithmic derivative give uniform
bounds for the full product and its correction from one.
Source: 09-subdivision.tex:223–254. -/
theorem complex_product_correction_bounds {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) (u : ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hdiff : ∀ i ∈ s, DifferentiableAt ℂ (f i) u)
    (hnorm : ∀ i ∈ s, ‖f i u‖ ≤ 2)
    (hclose : ∀ i ∈ s, ‖f i u - 1‖ ≤ δ)
    (hlog : ∀ i ∈ s, ‖u * deriv (f i) u‖ ≤ δ) :
    ‖∏ i ∈ s, f i u‖ ≤ (2 : ℝ) ^ s.card ∧
      ‖(∏ i ∈ s, f i u) - 1‖ ≤ (s.card : ℝ) * 2 ^ s.card * δ ∧
      ‖u * deriv (fun z => ∏ i ∈ s, f i z) u‖ ≤ (s.card : ℝ) * 2 ^ s.card * δ := by
  classical
  revert hdiff hnorm hclose hlog
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    intro hdiff hnorm hclose hlog
    have hd := hdiff i (Finset.mem_insert_self _ _)
    have hns := fun j hj => hnorm j (Finset.mem_insert_of_mem hj)
    obtain ⟨hprod, hcorr, hderiv⟩ := ih
      (fun j hj => hdiff j (Finset.mem_insert_of_mem hj)) hns
      (fun j hj => hclose j (Finset.mem_insert_of_mem hj))
      (fun j hj => hlog j (Finset.mem_insert_of_mem hj))
    have hp : DifferentiableAt ℂ (fun z => ∏ j ∈ s, f j z) u :=
      DifferentiableAt.fun_finsetProd (fun j hj => hdiff j (Finset.mem_insert_of_mem hj))
    have hni := hnorm i (Finset.mem_insert_self _ _)
    have hci := hclose i (Finset.mem_insert_self _ _)
    have hli := hlog i (Finset.mem_insert_self _ _)
    have hpow : 1 ≤ (2 : ℝ) ^ s.card := one_le_pow₀ (by norm_num)
    have hpowδ : 0 ≤ (2 : ℝ) ^ s.card * δ := mul_nonneg (by positivity) hδ
    have herror : ‖f i u * (∏ j ∈ s, f j u) - 1‖ ≤
        2 * ((s.card : ℝ) * 2 ^ s.card * δ) + δ := by
      have heq : f i u * (∏ j ∈ s, f j u) - 1 =
          f i u * ((∏ j ∈ s, f j u) - 1) + (f i u - 1) := by ring
      rw [heq]
      calc
        ‖f i u * ((∏ j ∈ s, f j u) - 1) + (f i u - 1)‖ ≤
            ‖f i u‖ * ‖(∏ j ∈ s, f j u) - 1‖ + ‖f i u - 1‖ := by
          simpa only [norm_mul] using norm_add_le
            (f i u * ((∏ j ∈ s, f j u) - 1)) (f i u - 1)
        _ ≤ 2 * ((s.card : ℝ) * 2 ^ s.card * δ) + δ :=
          add_le_add (mul_le_mul hni hcorr (norm_nonneg _) (by norm_num)) hci
    have hderiv' : ‖u * deriv (fun z => f i z * ∏ j ∈ s, f j z) u‖ ≤
        δ * 2 ^ s.card + 2 * ((s.card : ℝ) * 2 ^ s.card * δ) := by
      have hder : HasDerivAt (fun z : ℂ => f i z * ∏ j ∈ s, f j z)
          (deriv (f i) u * (∏ j ∈ s, f j u) +
            f i u * deriv (fun z => ∏ j ∈ s, f j z) u) u :=
        hd.hasDerivAt.mul hp.hasDerivAt
      rw [hder.deriv]
      have heq : u * (deriv (f i) u * (∏ j ∈ s, f j u) +
          f i u * deriv (fun z => ∏ j ∈ s, f j z) u) =
          (u * deriv (f i) u) * (∏ j ∈ s, f j u) +
            f i u * (u * deriv (fun z => ∏ j ∈ s, f j z) u) := by ring
      rw [heq]
      calc
        ‖(u * deriv (f i) u) * (∏ j ∈ s, f j u) +
            f i u * (u * deriv (fun z => ∏ j ∈ s, f j z) u)‖ ≤
          ‖u * deriv (f i) u‖ * ‖∏ j ∈ s, f j u‖ +
            ‖f i u‖ * ‖u * deriv (fun z => ∏ j ∈ s, f j z) u‖ := by
          simpa only [norm_mul] using norm_add_le
            ((u * deriv (f i) u) * (∏ j ∈ s, f j u))
            (f i u * (u * deriv (fun z => ∏ j ∈ s, f j z) u))
        _ ≤ δ * 2 ^ s.card + 2 * ((s.card : ℝ) * 2 ^ s.card * δ) :=
          add_le_add (mul_le_mul hli hprod (norm_nonneg _) hδ)
            (mul_le_mul hni hderiv (norm_nonneg _) (by norm_num))
    refine ⟨norm_complex_prod_le_two_pow _ _ hnorm, ?_, ?_⟩
    · simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
        Nat.cast_add, Nat.cast_one, pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right hpow hδ]
    · simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
        Nat.cast_add, Nat.cast_one, pow_succ]
      nlinarith

#print axioms norm_complex_prod_le_two_pow
#print axioms complex_product_correction_bounds

end Hilbert16.ScalarSubdivision
