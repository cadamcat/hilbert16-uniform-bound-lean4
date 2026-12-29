import Hilbert16.PackageProofs.PathEstimates.Construction.RealCalc
import Hilbert16.PackageProofs.PathEstimates.Construction.RealClasses
/-!
# Affine exponential sums with a separated leading term

`∑ c_j e^{f_j} + β` with first nonzero coefficient `c_{j₀} > 0`, later
scales relatively small and a bounded smooth remainder `β`: two-sided bounds
for the value and first derivative by the leading term, and jet bounds.
Source: 02-flags.tex:415–424,467–498.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimates

open Set Filter
open scoped Topology

variable {m : ℕ}

/-- The affine exponential sum. -/
def affSum (c : Fin m → ℝ) (f : Fin m → ℝ → ℝ) (β : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ j, c j * Real.exp (f j t) + β t

/-- The absolute coefficient mass. -/
def coeffMass (c : Fin m → ℝ) : ℝ := ∑ j, |c j|

theorem coeffMass_nonneg (c : Fin m → ℝ) : 0 ≤ coeffMass c :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

section

variable {c : Fin m → ℝ} {f : Fin m → ℝ → ℝ} {β : ℝ → ℝ} {j₀ : Fin m} {u : ℝ}

end

/-- Jets of an affine exponential sum, bounded by the leading scale. -/
theorem affSum_jets {c : Fin m → ℝ} {f : Fin m → ℝ → ℝ} {β : ℝ → ℝ} {j₀ : Fin m} {u : ℝ}
    {S : ℕ} (hf : ∀ j, Smooth (f j)) (hβ : Smooth β) (hbefore : ∀ j, j < j₀ → c j = 0)
    {K Cβ : ℝ} {P : ℕ} (hK : 0 ≤ K) (hCβ : 0 ≤ Cβ)
    (hZ : ∀ j, j₀ ≤ j → JetsAt S K P (fun t => Real.exp (f j t)) u)
    (hle : ∀ j, j₀ ≤ j → f j u ≤ f j₀ u) (hnn : ∀ j, j₀ ≤ j → 0 ≤ f j u)
    (hβj : ∀ r, 1 ≤ r → r ≤ S → |iteratedDeriv r β u| ≤ Cβ) :
    ∀ r, 1 ≤ r → r ≤ S → |iteratedDeriv r (affSum c f β) u| ≤
      (coeffMass c * K + Cβ) * Real.exp (f j₀ u) * plog P (Real.exp (f j₀ u)) := by
  intro r hr hrS
  have hsm : ∀ j, Smooth (fun t => c j * Real.exp (f j t)) := fun j => (hf j).exp.const_mul (c j)
  have hZ1 : 1 ≤ Real.exp (f j₀ u) := Real.one_le_exp (hnn j₀ le_rfl)
  have hpl := one_le_plog hZ1 P
  have hfun : affSum c f β = (fun t => ∑ j, c j * Real.exp (f j t)) + β := rfl
  rw [hfun, iteratedDeriv_add (ContDiff.contDiffAt (ContDiff.sum fun j _ => hsm j r))
    (hβ.contDiffAt r u), iteratedDeriv_fun_sum (fun j _ => (hsm j).contDiffAt r u)]
  have hterm : ∀ j ∈ Finset.univ, |iteratedDeriv r (fun t => c j * Real.exp (f j t)) u| ≤
      |c j| * (K * Real.exp (f j₀ u) * plog P (Real.exp (f j₀ u))) := by
    intro j _
    rw [iteratedDeriv_const_mul_field, abs_mul]
    by_cases hj : j₀ ≤ j
    · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      refine (hZ j hj r hr hrS).trans ?_
      have h1 : Real.exp (f j u) ≤ Real.exp (f j₀ u) := Real.exp_le_exp.2 (hle j hj)
      have h2 : 1 ≤ Real.exp (f j u) := Real.one_le_exp (hnn j hj)
      have h3 := plog_mono h2 h1 P
      have := plog_nonneg h2 P
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hK) h3 this (by positivity)
    · push Not at hj
      rw [hbefore j hj, abs_zero, zero_mul, zero_mul]
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.sum_mul] at hsum
  have hβr := hβj r hr hrS
  have hZP : 1 ≤ Real.exp (f j₀ u) * plog P (Real.exp (f j₀ u)) := by nlinarith
  calc |∑ j, iteratedDeriv r (fun t => c j * Real.exp (f j t)) u + iteratedDeriv r β u|
      ≤ |∑ j, iteratedDeriv r (fun t => c j * Real.exp (f j t)) u| + |iteratedDeriv r β u| :=
        abs_add_le _ _
    _ ≤ (∑ j, |c j|) * (K * Real.exp (f j₀ u) * plog P (Real.exp (f j₀ u))) + Cβ :=
        add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans hsum) hβr
    _ ≤ (coeffMass c * K + Cβ) * Real.exp (f j₀ u) * plog P (Real.exp (f j₀ u)) := by
        unfold coeffMass
        nlinarith

/-- `plog P (g / λ) ≤ 2^P plog P g` once `g ≥ 1/λ`. -/
theorem plog_div_le {g lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hg : 1 / lam ≤ g) (P : ℕ) :
    plog P (g / lam) ≤ 2 ^ P * plog P g := by
  have hl1 : 1 ≤ 1 / lam := by rw [le_div_iff₀ hlam]; linarith
  have hg1 : 1 ≤ g := hl1.trans hg
  have hg0 : 0 < g := by linarith
  have hlog : Real.log (g / lam) ≤ 2 * Real.log g := by
    rw [div_eq_mul_one_div, Real.log_mul hg0.ne' (by positivity)]
    have := Real.log_le_log (by positivity) hg
    linarith
  have h0 := Real.log_nonneg hg1
  have hgl : 1 ≤ g / lam := by rw [le_div_iff₀ hlam]; nlinarith
  unfold plog
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by linarith [Real.log_nonneg hgl]) (by linarith) P

end Hilbert16.PackageProofs.PathEstimates
