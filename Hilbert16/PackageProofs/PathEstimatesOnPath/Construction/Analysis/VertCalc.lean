import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.DerivBounds
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.ExponentialDerivatives
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.InverseDerivatives
/-!
# Jet bounds for complex functions of a real variable

Uniform bounds for derivatives of orders `1..S` of complex-valued functions
on an open set of the line, closed under sums, scalar multiples, products,
exponentials and inverses.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Set Filter
open scoped Topology

/-- Smoothness of all finite orders on a set. -/
def VSm (g : ℝ → ℂ) (U : Set ℝ) : Prop := ∀ n : ℕ, ContDiffOn ℝ n g U

/-- Jets of orders `1..S` bounded by `M` on `U`. -/
def VJ (S : ℕ) (M : ℝ) (g : ℝ → ℂ) (U : Set ℝ) : Prop :=
  ∀ w ∈ U, ∀ r, 1 ≤ r → r ≤ S → ‖iteratedDeriv r g w‖ ≤ M

variable {S : ℕ} {U : Set ℝ}

theorem VSm.contDiffAt {g : ℝ → ℂ} (hg : VSm g U) (hU : IsOpen U) {w : ℝ} (hw : w ∈ U) (n : ℕ) :
    ContDiffAt ℝ n g w := (hg n).contDiffAt (hU.mem_nhds hw)

theorem VSm.add {g h : ℝ → ℂ} (hg : VSm g U) (hh : VSm h U) : VSm (fun w => g w + h w) U :=
  fun n => (hg n).add (hh n)

theorem VSm.sub {g h : ℝ → ℂ} (hg : VSm g U) (hh : VSm h U) : VSm (fun w => g w - h w) U :=
  fun n => (hg n).sub (hh n)

theorem VSm.mul {g h : ℝ → ℂ} (hg : VSm g U) (hh : VSm h U) : VSm (fun w => g w * h w) U :=
  fun n => (hg n).mul (hh n)

theorem VSm.const_mul {g : ℝ → ℂ} (hg : VSm g U) (c : ℂ) : VSm (fun w => c * g w) U :=
  fun n => contDiffOn_const.mul (hg n)

theorem VSm.cexp {g : ℝ → ℂ} (hg : VSm g U) : VSm (fun w => Complex.exp (g w)) U :=
  fun n => (Complex.contDiff_exp.comp_contDiffOn (hg n))

theorem VSm.inv {g : ℝ → ℂ} (hg : VSm g U) (hne : ∀ w ∈ U, g w ≠ 0) : VSm (fun w => (g w)⁻¹) U :=
  fun n => (hg n).inv hne

theorem VSm.const (c : ℂ) : VSm (fun _ => c) U := fun _ => contDiffOn_const

theorem VJ.mono {M M' : ℝ} {g : ℝ → ℂ} (h : VJ S M g U) (hM : M ≤ M') : VJ S M' g U :=
  fun w hw r h1 h2 => (h w hw r h1 h2).trans hM

theorem VJ.add {M₁ M₂ : ℝ} {g h : ℝ → ℂ} (hU : IsOpen U) (hg : VJ S M₁ g U) (hh : VJ S M₂ h U)
    (hgs : VSm g U) (hhs : VSm h U) : VJ S (M₁ + M₂) (fun w => g w + h w) U := by
  intro w hw r h1 h2
  rw [show (fun w => g w + h w) = g + h from rfl,
    iteratedDeriv_add (hgs.contDiffAt hU hw r) (hhs.contDiffAt hU hw r)]
  exact (norm_add_le _ _).trans (add_le_add (hg w hw r h1 h2) (hh w hw r h1 h2))

theorem VJ.sub {M₁ M₂ : ℝ} {g h : ℝ → ℂ} (hU : IsOpen U) (hg : VJ S M₁ g U) (hh : VJ S M₂ h U)
    (hgs : VSm g U) (hhs : VSm h U) : VJ S (M₁ + M₂) (fun w => g w - h w) U := by
  intro w hw r h1 h2
  rw [show (fun w => g w - h w) = g - h from rfl,
    iteratedDeriv_sub (hgs.contDiffAt hU hw r) (hhs.contDiffAt hU hw r)]
  exact (norm_sub_le _ _).trans (add_le_add (hg w hw r h1 h2) (hh w hw r h1 h2))

theorem VJ.const_mul {M : ℝ} {g : ℝ → ℂ} (hU : IsOpen U) (hg : VJ S M g U) (hgs : VSm g U)
    (c : ℂ) : VJ S (‖c‖ * M) (fun w => c * g w) U := by
  intro w hw r h1 h2
  rw [iteratedDeriv_const_mul c (hgs.contDiffAt hU hw r), norm_mul]
  exact mul_le_mul_of_nonneg_left (hg w hw r h1 h2) (norm_nonneg _)

theorem VJ.const_add {M : ℝ} {g : ℝ → ℂ} (hU : IsOpen U) (hg : VJ S M g U) (hgs : VSm g U)
    (c : ℂ) : VJ S M (fun w => c + g w) U := by
  intro w hw r h1 h2
  rw [iteratedDeriv_const_add (by omega) c]
  exact hg w hw r h1 h2

theorem VJ.cexp {M R : ℝ} {h : ℝ → ℂ} (hU : IsOpen U) (hh : VJ S M h U) (hhs : VSm h U)
    (hM : 0 ≤ M) (hR : ∀ w ∈ U, (h w).re ≤ R) :
    VJ S (Real.exp R * ((S.factorial : ℝ) * 4 ^ S * (1 + M) ^ S)) (fun w => Complex.exp (h w)) U := by
  intro w hw r h1 h2
  have hb := norm_iteratedDeriv_cexp_le (𝕜 := ℝ) hU hhs hw r hM
    (fun t ht1 htr => hh w hw t ht1 (htr.trans h2))
  refine hb.trans ?_
  rw [Complex.norm_exp]
  apply mul_le_mul (Real.exp_le_exp.2 (hR w hw)) _ (by positivity) (by positivity)
  apply mul_le_mul _ (pow_le_pow_right₀ (by linarith) h2) (by positivity) (by positivity)
  exact mul_le_mul (by exact_mod_cast Nat.factorial_le h2) (pow_le_pow_right₀ (by norm_num) h2)
    (by positivity) (by positivity)

theorem VJ.mul {M₁ M₂ A₁ A₂ : ℝ} {g h : ℝ → ℂ} (hU : IsOpen U) (hg : VJ S M₁ g U)
    (hh : VJ S M₂ h U) (hgs : VSm g U) (hhs : VSm h U) (hgA : ∀ w ∈ U, ‖g w‖ ≤ A₁)
    (hhA : ∀ w ∈ U, ‖h w‖ ≤ A₂) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) :
    VJ S (2 ^ S * ((M₁ + A₁) * (M₂ + A₂))) (fun w => g w * h w) U := by
  intro w hw r h1 h2
  have hA₁ : 0 ≤ A₁ := (norm_nonneg _).trans (hgA w hw)
  have hA₂ : 0 ≤ A₂ := (norm_nonneg _).trans (hhA w hw)
  have hall1 : ∀ i, i ≤ S → ‖iteratedDeriv i g w‖ ≤ M₁ + A₁ := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [iteratedDeriv_zero]; linarith [hgA w hw]
    · linarith [hg w hw i hi0 hi]
  have hall2 : ∀ i, i ≤ S → ‖iteratedDeriv i h w‖ ≤ M₂ + A₂ := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [iteratedDeriv_zero]; linarith [hhA w hw]
    · linarith [hh w hw i hi0 hi]
  refine (norm_iteratedDeriv_mul_le (𝕜 := ℝ) hU hgs hhs hw r).trans ?_
  have hterm : ∀ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * ‖iteratedDeriv i g w‖ *
      ‖iteratedDeriv (r - i) h w‖ ≤ (r.choose i : ℝ) * ((M₁ + A₁) * (M₂ + A₂)) := by
    intro i hi
    have hi' : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hall1 i (hi'.trans h2))
      (hall2 (r - i) ((Nat.sub_le r i).trans h2)) (norm_nonneg _) (by linarith)) (by positivity)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hchoose : (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ)) = 2 ^ r := by
    exact_mod_cast Nat.sum_range_choose r
  rw [hchoose]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h2) (by positivity)

theorem VJ.inv {M A : ℝ} {H : ℝ → ℂ} (hU : IsOpen U) (hHs : VSm H U)
    (hne : ∀ w ∈ U, H w ≠ 0) (hM0 : 0 ≤ M)
    (hrel : ∀ w ∈ U, ∀ t, 1 ≤ t → t ≤ S → ‖iteratedDeriv t H w‖ ≤ M * ‖H w‖)
    (hA : ∀ w ∈ U, ‖H w‖⁻¹ ≤ A) :
    VJ S (A * ((S.factorial : ℝ) * 4 ^ S * (1 + M) ^ S)) (fun w => (H w)⁻¹) U := by
  intro w hw r h1 h2
  have hb := norm_iteratedDeriv_inv_le (𝕜 := ℝ) hU hHs hne hw r hM0
    (fun t ht1 htr => hrel w hw t ht1 (htr.trans h2))
  refine hb.trans (mul_le_mul (hA w hw) ?_ (by positivity)
    ((inv_nonneg.2 (norm_nonneg _)).trans (hA w hw)))
  apply mul_le_mul _ (pow_le_pow_right₀ (by linarith) h2) (by positivity) (by positivity)
  exact mul_le_mul (by exact_mod_cast Nat.factorial_le h2) (pow_le_pow_right₀ (by norm_num) h2)
    (by positivity) (by positivity)

theorem VJ.zero (U : Set ℝ) : VJ S 0 (fun _ => (0 : ℂ)) U := by
  intro w _ r h1 _
  rw [show (fun _ : ℝ => (0 : ℂ)) = fun _ => (0 : ℂ) from rfl]
  simp [iteratedDeriv_const, show r ≠ 0 by omega]

theorem VJ.sum {ι : Type*} (s : Finset ι) {M : ι → ℝ} {g : ι → ℝ → ℂ} (hU : IsOpen U)
    (hg : ∀ i ∈ s, VJ S (M i) (g i) U) (hgs : ∀ i, VSm (g i) U) :
    VJ S (∑ i ∈ s, M i) (fun w => ∑ i ∈ s, g i w) U := by
  intro w hw r h1 h2
  rw [iteratedDeriv_fun_sum (fun i _ => (hgs i).contDiffAt hU hw r)]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => hg i hi w hw r h1 h2)

theorem VSm.sum {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℂ} (hgs : ∀ i, VSm (g i) U) :
    VSm (fun w => ∑ i ∈ s, g i w) U := fun n => ContDiffOn.sum fun i _ => hgs i n

theorem VJ.congr {M : ℝ} {g h : ℝ → ℂ} (hU : IsOpen U) (heq : EqOn g h U) (hh : VJ S M h U) :
    VJ S M g U := by
  intro w hw r h1 h2
  rw [heq.iteratedDeriv_of_isOpen hU r hw]
  exact hh w hw r h1 h2

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis
