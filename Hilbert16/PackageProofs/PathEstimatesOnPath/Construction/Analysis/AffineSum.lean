import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealClasses
/-!
# Affine exponential sums with a separated leading term

`∑ c_j e^{f_j} + β` with first nonzero coefficient `c_{j₀} > 0`, later
scales relatively small and a bounded smooth remainder `β`: two-sided bounds
for the value and first derivative by the leading term, and jet bounds.
Source: 02-flags.tex:415–424,467–498.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Set Filter
open scoped Topology

variable {m : ℕ}

/-- The affine exponential sum. -/
def affSum (c : Fin m → ℝ) (f : Fin m → ℝ → ℝ) (β : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ j, c j * Real.exp (f j t) + β t

theorem affSum_smooth {c : Fin m → ℝ} {f : Fin m → ℝ → ℝ} {β : ℝ → ℝ} (hf : ∀ j, Smooth (f j))
    (hβ : Smooth β) : Smooth (affSum c f β) := by
  intro n
  unfold affSum
  exact (ContDiff.sum (fun j _ => contDiff_const.mul ((hf j).exp n))).add (hβ n)

/-- The absolute coefficient mass. -/
def coeffMass (c : Fin m → ℝ) : ℝ := ∑ j, |c j|

theorem coeffMass_nonneg (c : Fin m → ℝ) : 0 ≤ coeffMass c :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem abs_le_coeffMass (c : Fin m → ℝ) (j : Fin m) : |c j| ≤ coeffMass c :=
  Finset.single_le_sum (f := fun j => |c j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)

/-- The smallness ratio for later scales. -/
def affRatio (c : Fin m → ℝ) (j₀ : Fin m) : ℝ := c j₀ / (8 * (coeffMass c + 1))

theorem affRatio_pos {c : Fin m → ℝ} {j₀ : Fin m} (h : 0 < c j₀) : 0 < affRatio c j₀ := by
  unfold affRatio; have := coeffMass_nonneg c; positivity

theorem affRatio_le_one {c : Fin m → ℝ} {j₀ : Fin m} (h : 0 < c j₀) : affRatio c j₀ ≤ 1 := by
  unfold affRatio
  have h1 := abs_le_coeffMass c j₀
  rw [abs_of_pos h] at h1
  rw [div_le_one (by have := coeffMass_nonneg c; positivity)]
  linarith

theorem affRatio_mul_mass_le {c : Fin m → ℝ} {j₀ : Fin m} (h : 0 < c j₀) :
    affRatio c j₀ * coeffMass c ≤ c j₀ / 8 := by
  unfold affRatio
  have := coeffMass_nonneg c
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- Pointwise hypotheses at `u`. -/
structure AffineHyp (c : Fin m → ℝ) (f : Fin m → ℝ → ℝ) (β : ℝ → ℝ) (j₀ : Fin m) (u : ℝ) :
    Prop where
  before : ∀ j, j < j₀ → c j = 0
  lead_pos : 0 < c j₀
  small : ∀ j, j₀ < j → Real.exp (f j u) ≤ affRatio c j₀ * Real.exp (f j₀ u)
  rate_le : ∀ j, j₀ < j → deriv (f j) u ≤ deriv (f j₀) u
  rate_nonneg : ∀ j, j₀ ≤ j → 0 ≤ deriv (f j) u
  rem_value : |β u| ≤ c j₀ / 8 * Real.exp (f j₀ u)
  rem_deriv : |deriv β u| ≤ c j₀ / 8 * (Real.exp (f j₀ u) * deriv (f j₀) u)

section

variable {c : Fin m → ℝ} {f : Fin m → ℝ → ℝ} {β : ℝ → ℝ} {j₀ : Fin m} {u : ℝ}

/-- The later terms of a sum weighted by `w`. -/
theorem later_sum_le (h : AffineHyp c f β j₀ u) {w : Fin m → ℝ} (hw : ∀ j, j₀ ≤ j → 0 ≤ w j)
    (hwle : ∀ j, j₀ < j → w j ≤ w j₀) :
    |∑ j ∈ Finset.univ.filter (j₀ < ·), c j * (Real.exp (f j u) * w j)| ≤
      c j₀ / 8 * (Real.exp (f j₀ u) * w j₀) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ j ∈ Finset.univ.filter (j₀ < ·),
      |c j * (Real.exp (f j u) * w j)| ≤ |c j| * (affRatio c j₀ * (Real.exp (f j₀ u) * w j₀)) := by
    intro j hj
    have hj' : j₀ < j := (Finset.mem_filter.1 hj).2
    rw [abs_mul, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hw j hj'.le))]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    calc Real.exp (f j u) * w j ≤ affRatio c j₀ * Real.exp (f j₀ u) * w j₀ :=
          mul_le_mul (h.small j hj') (hwle j hj') (hw j hj'.le)
            (mul_nonneg (affRatio_pos h.lead_pos).le (Real.exp_pos _).le)
      _ = _ := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hsub : ∑ j ∈ Finset.univ.filter (j₀ < ·), |c j| ≤ coeffMass c :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => abs_nonneg _)
  have hpos : 0 ≤ affRatio c j₀ * (Real.exp (f j₀ u) * w j₀) :=
    mul_nonneg (affRatio_pos h.lead_pos).le (mul_nonneg (Real.exp_pos _).le (hw j₀ le_rfl))
  calc (∑ j ∈ Finset.univ.filter (j₀ < ·), |c j|) * (affRatio c j₀ * (Real.exp (f j₀ u) * w j₀))
      ≤ coeffMass c * (affRatio c j₀ * (Real.exp (f j₀ u) * w j₀)) :=
        mul_le_mul_of_nonneg_right hsub hpos
    _ = (affRatio c j₀ * coeffMass c) * (Real.exp (f j₀ u) * w j₀) := by ring
    _ ≤ c j₀ / 8 * (Real.exp (f j₀ u) * w j₀) :=
        mul_le_mul_of_nonneg_right (affRatio_mul_mass_le h.lead_pos)
          (mul_nonneg (Real.exp_pos _).le (hw j₀ le_rfl))

/-- Splitting the sum at the leading index. -/
theorem sum_split (h : AffineHyp c f β j₀ u) (w : Fin m → ℝ) :
    ∑ j, c j * (Real.exp (f j u) * w j) =
      c j₀ * (Real.exp (f j₀ u) * w j₀) +
        ∑ j ∈ Finset.univ.filter (j₀ < ·), c j * (Real.exp (f j u) * w j) := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j₀ < j)
    (fun j => c j * (Real.exp (f j u) * w j))
  rw [← hsplit]
  have hrest : ∑ j ∈ Finset.univ.filter (fun j => ¬ j₀ < j), c j * (Real.exp (f j u) * w j) =
      c j₀ * (Real.exp (f j₀ u) * w j₀) := by
    rw [Finset.sum_eq_single j₀]
    · intro j hj hne
      have hj' : j < j₀ := lt_of_le_of_ne (not_lt.1 (Finset.mem_filter.1 hj).2) hne
      rw [h.before j hj', zero_mul]
    · intro hj; exfalso; apply hj; simp
  rw [hrest, add_comm]

theorem affSum_bounds (h : AffineHyp c f β j₀ u) :
    3 / 4 * c j₀ * Real.exp (f j₀ u) ≤ affSum c f β u ∧
      affSum c f β u ≤ 2 * coeffMass c * Real.exp (f j₀ u) := by
  have hs := sum_split h (fun _ => 1)
  simp only [mul_one] at hs
  have hl := later_sum_le h (w := fun _ => 1) (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
  simp only [mul_one] at hl
  have hb := h.rem_value
  have hc := abs_le_coeffMass c j₀
  rw [abs_of_pos h.lead_pos] at hc
  have hZ := Real.exp_pos (f j₀ u)
  unfold affSum
  rw [hs]
  constructor
  · have := neg_abs_le (∑ j ∈ Finset.univ.filter (j₀ < ·), c j * Real.exp (f j u))
    have := neg_abs_le (β u)
    nlinarith
  · have := le_abs_self (∑ j ∈ Finset.univ.filter (j₀ < ·), c j * Real.exp (f j u))
    have := le_abs_self (β u)
    have h1 : c j₀ * Real.exp (f j₀ u) ≤ coeffMass c * Real.exp (f j₀ u) :=
      mul_le_mul_of_nonneg_right hc hZ.le
    have h2 := h.lead_pos
    have h3 : 0 ≤ c j₀ * Real.exp (f j₀ u) := by positivity
    linarith

theorem hasDerivAt_affSum {c : Fin m → ℝ} {f : Fin m → ℝ → ℝ} {β : ℝ → ℝ} (hf : ∀ j, Smooth (f j))
    (hβ : Smooth β) (u : ℝ) :
    HasDerivAt (affSum c f β)
      (∑ j, c j * (Real.exp (f j u) * deriv (f j) u) + deriv β u) u := by
  have hd : ∀ j, HasDerivAt (f j) (deriv (f j) u) u := fun j =>
    (((hf j) 1).differentiable (by norm_num) u).hasDerivAt
  have hβd : HasDerivAt β (deriv β u) u := ((hβ 1).differentiable (by norm_num) u).hasDerivAt
  unfold affSum
  exact (HasDerivAt.fun_sum (fun j _ => ((hd j).exp).const_mul (c j))).add hβd

theorem affSum_deriv_bounds (hf : ∀ j, Smooth (f j)) (hβ : Smooth β) (h : AffineHyp c f β j₀ u) :
    3 / 4 * c j₀ * (Real.exp (f j₀ u) * deriv (f j₀) u) ≤ deriv (affSum c f β) u ∧
      deriv (affSum c f β) u ≤ 2 * coeffMass c * (Real.exp (f j₀ u) * deriv (f j₀) u) := by
  rw [(hasDerivAt_affSum hf hβ u).deriv]
  have hs := sum_split h (fun j => deriv (f j) u)
  have hl := later_sum_le h (w := fun j => deriv (f j) u) h.rate_nonneg h.rate_le
  have hb := h.rem_deriv
  have hc := abs_le_coeffMass c j₀
  rw [abs_of_pos h.lead_pos] at hc
  have hZ : 0 ≤ Real.exp (f j₀ u) * deriv (f j₀) u :=
    mul_nonneg (Real.exp_pos _).le (h.rate_nonneg j₀ le_rfl)
  rw [hs]
  constructor
  · have := neg_abs_le (∑ j ∈ Finset.univ.filter (j₀ < ·),
      c j * (Real.exp (f j u) * deriv (f j) u))
    have := neg_abs_le (deriv β u)
    nlinarith
  · have := le_abs_self (∑ j ∈ Finset.univ.filter (j₀ < ·),
      c j * (Real.exp (f j u) * deriv (f j) u))
    have := le_abs_self (deriv β u)
    have h1 : c j₀ * (Real.exp (f j₀ u) * deriv (f j₀) u) ≤
        coeffMass c * (Real.exp (f j₀ u) * deriv (f j₀) u) := mul_le_mul_of_nonneg_right hc hZ
    have h2 := h.lead_pos
    have h3 : 0 ≤ c j₀ * (Real.exp (f j₀ u) * deriv (f j₀) u) := mul_nonneg h2.le hZ
    linarith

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

/-- Converting a jet bound by a comparable scale into a jet bound by the value. -/
theorem jetsAt_of_le_mul {S : ℕ} {g : ℝ → ℝ} {u Z K lam : ℝ} {P : ℕ} (hlam : 0 < lam)
    (hlam1 : lam ≤ 1) (hZ : lam * Z ≤ g u) (hZ1 : 1 ≤ Z) (hg : 1 / lam ≤ g u) (hK : 0 ≤ K)
    (hd : ∀ r, 1 ≤ r → r ≤ S → |iteratedDeriv r g u| ≤ K * Z * plog P Z) :
    JetsAt S (K / lam * 2 ^ P) P g u := by
  intro r hr hrS
  refine (hd r hr hrS).trans ?_
  have hZg : Z ≤ g u / lam := by rw [le_div_iff₀ hlam]; linarith
  have h1 := plog_mono hZ1 hZg P
  have h2 := plog_div_le hlam hlam1 hg P
  have hpl := plog_nonneg hZ1 P
  calc K * Z * plog P Z ≤ K * (g u / lam) * (2 ^ P * plog P (g u)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hZg hK) (h1.trans h2) hpl (by
          have : 0 ≤ g u / lam := by
            have := (one_le_div hlam).mpr hlam1 |>.trans hg; positivity
          positivity)
    _ = K / lam * 2 ^ P * g u * plog P (g u) := by ring

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis
