import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PowerBoundaryJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ScalarSubJetBound
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorGrowth
import Hilbert16.PacketCalculus.ExponentialTranslation
/-! # Polynomial perturbations of bounded aggregate increments -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- A coarse power bound uniform over all sublists of a fixed length. -/
theorem subJetBound_power_bounded {q : ℕ} {f : ComplexSpace q → ℂ}
    {U : Set (ComplexSpace q)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {x : ComplexSpace q} (hx : x ∈ U)
    {word : List (ComplexDerivativeSlot q)} {r : ℕ} (hr : word.length ≤ r)
    {A : ℝ} (hA : 0 ≤ A) (hbound : SubJetBound f x word A) (n : ℕ) :
    SubJetBound (fun y => f y ^ n) x word (((2 : ℝ) ^ r * A) ^ n) := by
  induction n with
  | zero => simpa using subJetBound_const (1 : ℂ) x word
  | succ n ih =>
      have hh := subJetBound_mul hU (hf.pow n) hf hx ih hbound
      simp only [pow_succ]
      refine hh.mono ?_
      have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr
      have hh := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ ((2 : ℝ) ^ r * A) ^ n)) hA
      nlinarith

/-- Only a numerical constant changes when a bounded polynomial argument
is perturbed. The perturbation size remains a separate linear factor. -/
def powerPerturbationConst (r : ℕ) (A : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (2 : ℝ) ^ r * (powerPerturbationConst r A n * A + ((2 : ℝ) ^ r * A) ^ n)

theorem powerPerturbationConst_nonneg (r : ℕ) {A : ℝ} (hA : 0 ≤ A) (n : ℕ) :
    0 ≤ powerPerturbationConst r A n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => simp only [powerPerturbationConst]; positivity

theorem subJetBound_power_sub_of_bounded {q : ℕ} {f g : ComplexSpace q → ℂ}
    {U : Set (ComplexSpace q)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    {x : ComplexSpace q} (hx : x ∈ U)
    {word : List (ComplexDerivativeSlot q)} {r : ℕ} (hr : word.length ≤ r)
    {A E : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hfa : SubJetBound f x word A) (hga : SubJetBound g x word A)
    (herror : SubJetBound (fun y => f y - g y) x word E) (n : ℕ) :
    SubJetBound (fun y => f y ^ n - g y ^ n) x word
      (powerPerturbationConst r A n * E) := by
  induction n with
  | zero => simpa [powerPerturbationConst] using subJetBound_const (0 : ℂ) x word
  | succ n ih =>
      have hp := subJetBound_power_bounded hU hg hx hr hA hga n
      have h1 := subJetBound_mul hU ((hf.pow n).sub (hg.pow n)) hf hx ih hfa
      have h2 := subJetBound_mul hU (hg.pow n) (hf.sub hg) hx hp herror
      have hh := subJetBound_add hU (((hf.pow n).sub (hg.pow n)).mul hf)
        ((hg.pow n).mul (hf.sub hg)) hx h1 h2
      have heq : (fun y => (f y ^ n - g y ^ n) * f y + g y ^ n * (f y - g y)) =
          fun y => f y ^ (n + 1) - g y ^ (n + 1) := by
        funext y
        simp only [pow_succ]
        ring
      rw [heq] at hh
      refine hh.mono ?_
      have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr
      have h1le := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow
        (mul_nonneg (powerPerturbationConst_nonneg r hA n) hE)) hA
      have h2le := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow
        (by positivity : 0 ≤ ((2 : ℝ) ^ r * A) ^ n)) hE
      simp only [powerPerturbationConst]
      nlinarith

/-- The analytic order affects the Lipschitz constant, while the error
retains its full decay without any additional coefficient margin. -/
theorem subJetBound_exponentialTaylor_sub_of_bounded {q : ℕ} {f g : ComplexSpace q → ℂ}
    {U : Set (ComplexSpace q)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    {x : ComplexSpace q} (hx : x ∈ U)
    {word : List (ComplexDerivativeSlot q)} {r : ℕ} (hr : word.length ≤ r)
    {A E : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hfa : SubJetBound f x word A) (hga : SubJetBound g x word A)
    (herror : SubJetBound (fun y => f y - g y) x word E) (N : ℕ) :
    SubJetBound (fun y => exponentialTaylor N (f y) - exponentialTaylor N (g y)) x word
      ((∑ n ∈ Finset.range N, ‖((n.factorial : ℂ)⁻¹)‖ * powerPerturbationConst r A n) * E) := by
  let fs := fun n y => ((n.factorial : ℂ)⁻¹) * (f y ^ n - g y ^ n)
  have hterm : ∀ n ∈ (Finset.range N).toList, SubJetBound (fs n) x word
      (‖((n.factorial : ℂ)⁻¹)‖ * powerPerturbationConst r A n * E) := by
    intro n _
    have hh := subJetBound_scalar_mul hU ((hf.pow n).sub (hg.pow n)) hx ((n.factorial : ℂ)⁻¹)
      (subJetBound_power_sub_of_bounded hU hf hg hx hr hA hE hfa hga herror n)
    exact hh.mono (le_of_eq (by ring))
  have hh := subJetBound_list_sum (Finset.range N).toList hU
    (fun n _ => contDiffOn_const.mul ((hf.pow n).sub (hg.pow n))) hx hterm
  simp only [Finset.sum_map_toList] at hh
  have heq : (fun y => ∑ n ∈ Finset.range N, fs n y) =
      fun y => exponentialTaylor N (f y) - exponentialTaylor N (g y) := by
    funext y
    simp only [fs, mul_sub, Finset.sum_sub_distrib, exponentialTaylor, div_eq_mul_inv]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro n _ <;> ring
  rw [heq] at hh
  simpa only [Finset.sum_mul] using hh

end Hilbert16.ExponentialMonomial
