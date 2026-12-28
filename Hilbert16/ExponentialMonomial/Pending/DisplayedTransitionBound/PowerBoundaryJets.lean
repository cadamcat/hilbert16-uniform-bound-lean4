import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PowerBoundaryAlgebra
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ScalarSubJetBound
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SubJetSeriesBounds
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorGrowth
import Hilbert16.PacketCalculus.ExponentialTranslation
/-! # Propagation of finitely many power cutoff errors -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- Propagating a power error costs only constants when the aggregate
increment has bounded jets. -/
def powerBoundaryConst (r : ℕ) (A : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (2 : ℝ) ^ r * powerBoundaryConst r A n * A + 1

theorem powerBoundaryConst_nonneg (r : ℕ) {A : ℝ} (hA : 0 ≤ A) (n : ℕ) :
    0 ≤ powerBoundaryConst r A n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => simp only [powerBoundaryConst]; positivity

/-- A common boundary bound propagates to every complete power, including
powers beyond the finite formal cutoff. -/
theorem subJetBound_power_of_boundary {q : ℕ} {f : ComplexSpace q → ℂ}
    (g : ℕ → ComplexSpace q → ℂ) {U : Set (ComplexSpace q)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hg : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (g n) U)
    (hg0 : g 0 = fun _ => 1) {x : ComplexSpace q} (hx : x ∈ U)
    {word : List (ComplexDerivativeSlot q)} {r : ℕ} (hr : word.length ≤ r)
    {A E : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E) (hbound : SubJetBound f x word A)
    (hboundary : ∀ n, SubJetBound (fun y => g n y * f y - g (n + 1) y) x word E)
    (n : ℕ) :
    SubJetBound (fun y => f y ^ n - g n y) x word (powerBoundaryConst r A n * E) := by
  induction n with
  | zero => simpa [hg0, powerBoundaryConst] using subJetBound_const (0 : ℂ) x word
  | succ n ih =>
      have he := subJetBound_mul hU ((hf.pow n).sub (hg n)) hf hx ih hbound
      have hh := subJetBound_add hU (((hf.pow n).sub (hg n)).mul hf)
        (((hg n).mul hf).sub (hg (n + 1))) hx he (hboundary n)
      have heq : (fun y => (f y ^ n - g n y) * f y +
          (g n y * f y - g (n + 1) y)) = fun y => f y ^ (n + 1) - g (n + 1) y := by
        funext y
        rw [pow_succ]
        ring
      rw [heq] at hh
      refine hh.mono ?_
      have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr
      have hCE : 0 ≤ powerBoundaryConst r A n * E :=
        mul_nonneg (powerBoundaryConst_nonneg r hA n) hE
      have hc := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpow hCE) hA
      simp only [powerBoundaryConst]
      nlinarith

/-- A finite exponential polynomial inherits the same decay as the fixed
multiplication boundaries. Its analytic order affects only the constant. -/
theorem subJetBound_exponentialTaylor_of_boundary {q : ℕ} {f : ComplexSpace q → ℂ}
    (g : ℕ → ComplexSpace q → ℂ) {U : Set (ComplexSpace q)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hg : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (g n) U)
    (hg0 : g 0 = fun _ => 1) {x : ComplexSpace q} (hx : x ∈ U)
    {word : List (ComplexDerivativeSlot q)} {r : ℕ} (hr : word.length ≤ r)
    {A E : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E) (hbound : SubJetBound f x word A)
    (hboundary : ∀ n, SubJetBound (fun y => g n y * f y - g (n + 1) y) x word E)
    (N : ℕ) :
    SubJetBound (fun y => exponentialTaylor N (f y) -
      ∑ n ∈ Finset.range N, ((n.factorial : ℂ)⁻¹) * g n y) x word
      ((∑ n ∈ Finset.range N, ‖((n.factorial : ℂ)⁻¹)‖ * powerBoundaryConst r A n) * E) := by
  let fs := fun n y => ((n.factorial : ℂ)⁻¹) * (f y ^ n - g n y)
  have hsm : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (fs n) U := fun n =>
    contDiffOn_const.mul ((hf.pow n).sub (hg n))
  have hterm : ∀ n ∈ (Finset.range N).toList, SubJetBound (fs n) x word
      (‖((n.factorial : ℂ)⁻¹)‖ * powerBoundaryConst r A n * E) := by
    intro n _
    have hh := subJetBound_scalar_mul hU ((hf.pow n).sub (hg n)) hx ((n.factorial : ℂ)⁻¹)
      (subJetBound_power_of_boundary g hU hf hg hg0 hx hr hA hE hbound hboundary n)
    exact hh.mono (le_of_eq (by ring))
  have hh := subJetBound_list_sum (Finset.range N).toList hU (fun n _ => hsm n) hx hterm
  simp only [Finset.sum_map_toList] at hh
  have heq : (fun y => ∑ n ∈ Finset.range N, fs n y) = fun y => exponentialTaylor N (f y) -
      ∑ n ∈ Finset.range N, ((n.factorial : ℂ)⁻¹) * g n y := by
    funext y
    simp only [fs, mul_sub, Finset.sum_sub_distrib, exponentialTaylor, div_eq_mul_inv]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [heq] at hh
  simpa only [Finset.sum_mul] using hh

end Hilbert16.ExponentialMonomial
