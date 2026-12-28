import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.ChargeSeriesNorm
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.OptimalGevreySum
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # Frozen optimal inner sums at a fixed outer degree -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint

variable {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}

/-- Let `G₀ := (X.formal_bound word sign n' π).choose` and take the
charge-series constant for five variables. At fixed outer degree `r`,
the coefficient bound is `Cseries * G₀^(r+j+1) * r! * j!`.
Membership of the prefactor gives `propInner ≤ 1/(8*max 1 G₀)`;
the floor bound and the inverse-anchor bound then give
`G₀ * binOrderInner * norm z ≤ 3/8 ≤ 1/2`.
Divide the coefficients by the positive fixed factor
`Cseries * G₀^r * r!` and apply `norm_optimalGevreySum_le`.
Take `C := 2*Cseries`. Source: `06-additive.tex:1279–1384,1436–1450`;
`07-regular.tex:459–477`. -/
theorem exists_frozenInnerFormalSum_bound (X : AdditiveChargeData K model)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (hπ : π ∈ X.prefactors word sign n') :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (r : ℕ) (p : ℤ)
      (ζ : Fin 5 → ℂ) (w : ComplexSpace a) (z : ℂ),
      ‖ζ‖ ≤ X.radius → w ∈ X.room → ‖z‖ ≤ 4 / binAnchor p →
      ‖∑ j ∈ Finset.range (binOrderInner X word sign n' p),
          chargeSeries (fun κ => X.formal word sign n' π r j κ w) ζ * z ^ j‖ ≤
        C * (X.formal_bound word sign n' π).choose ^ (r + 1) * (r.factorial : ℝ) := by
  classical
  have hspec := (X.formal_bound word sign n' π).choose_spec
  set G₀ := (X.formal_bound word sign n' π).choose
  have hG₀pos : 0 < G₀ := hspec.1
  have hG₀bound := hspec.2
  obtain ⟨Cseries, hCseries, hseries⟩ := exists_chargeSeries_norm_bound 5
  refine ⟨2 * Cseries, ?_, ?_⟩
  · linarith
  · intro r p ζ w z hζ hw hz
    have hA : 0 < binAnchor p := binAnchor_pos p
    -- membership of `π` puts `1 / (8 * max 1 G₀)` into the image folded by `propInner`
    have hprop_le : propInner X word sign n' ≤ 1 / (8 * max 1 G₀) := by
      unfold propInner
      dsimp only
      refine (min_le_right _ _).trans ?_
      have hmem :
          min (X.inner_formal word sign n' π).choose_spec.choose (1 / (8 * max 1 G₀)) ∈
            (X.prefactors word sign n').image fun π =>
              min (X.inner_formal word sign n' π).choose_spec.choose
                (1 / (8 * max 1 (X.formal_bound word sign n' π).choose)) :=
        Finset.mem_image_of_mem _ hπ
      exact ((Finset.fold_min_le _).mpr (Or.inr ⟨_, hmem, le_refl _⟩)).trans (min_le_right _ _)
    have hprop_nonneg : 0 ≤ propInner X word sign n' := by
      unfold propInner
      dsimp only
      refine le_min (by norm_num) ?_
      rw [Finset.le_fold_min]
      refine ⟨by norm_num, ?_⟩
      intro t ht
      obtain ⟨π', _, rfl⟩ := Finset.mem_image.mp ht
      have hprop₀ : 0 ≤ (X.inner_formal word sign n' π').choose_spec.choose :=
        (X.inner_formal word sign n' π').choose_spec.choose_spec.2.1.le
      have hden : 0 ≤ 8 * max (1 : ℝ) (X.formal_bound word sign n' π').choose := by
        have hG' : 0 < (X.formal_bound word sign n' π').choose :=
          (X.formal_bound word sign n' π').choose_spec.1
        exact (mul_pos (by norm_num) (lt_of_lt_of_le one_pos (le_max_left _ _))).le
      exact le_min hprop₀ (div_nonneg (by norm_num) hden)
    have hJ_le : (binOrderInner X word sign n' p : ℝ) ≤
        (3 / 4) * propInner X word sign n' * binAnchor p := by
      unfold binOrderInner
      exact Nat.floor_le (mul_nonneg (mul_nonneg (by norm_num) hprop_nonneg) hA.le)
    have hAz : binAnchor p * ‖z‖ ≤ 4 := by
      calc binAnchor p * ‖z‖ ≤ binAnchor p * (4 / binAnchor p) :=
            mul_le_mul_of_nonneg_left hz hA.le
        _ = 4 := by field_simp [hA.ne']
    have hMpos : 0 < max 1 G₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hM : G₀ ≤ max 1 G₀ := le_max_right _ _
    -- `G₀ * propInner ≤ 1/8`, so `G₀ * binOrderInner * ‖z‖ ≤ 3/8 ≤ 1/2`
    have hGP : G₀ * propInner X word sign n' ≤ 1 / 8 := by
      calc G₀ * propInner X word sign n' ≤ G₀ * (1 / (8 * max 1 G₀)) :=
            mul_le_mul_of_nonneg_left hprop_le hG₀pos.le
        _ ≤ 1 / 8 := by
            rw [mul_one_div, div_le_iff₀ (mul_pos (by norm_num) hMpos)]
            linarith
    have hsmall : G₀ * (binOrderInner X word sign n' p : ℝ) * ‖z‖ ≤ 1 / 2 := by
      calc G₀ * (binOrderInner X word sign n' p : ℝ) * ‖z‖
          ≤ G₀ * ((3 / 4) * propInner X word sign n' * binAnchor p) * ‖z‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ_le hG₀pos.le) (norm_nonneg z)
        _ = (3 / 4) * (G₀ * propInner X word sign n' ) * (binAnchor p * ‖z‖) := by ring
        _ ≤ (3 / 4) * (1 / 8) * 4 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hGP (by norm_num)) hAz
              (mul_nonneg hA.le (norm_nonneg z)) (by norm_num)
        _ ≤ 1 / 2 := by norm_num
    set factor : ℝ := Cseries * G₀ ^ r * (r.factorial : ℝ)
    have hfactor_pos : 0 < factor := by
      unfold factor
      exact mul_pos (mul_pos (lt_of_lt_of_le one_pos hCseries) (pow_pos hG₀pos r))
        (Nat.cast_pos.mpr (Nat.factorial_pos r))
    have hfactorC : (factor : ℂ) ≠ 0 := by exact_mod_cast hfactor_pos.ne'
    have hcoeff : ∀ j : ℕ, j < binOrderInner X word sign n' p →
        ‖chargeSeries (fun κ => X.formal word sign n' π r j κ w) ζ / (factor : ℂ)‖ ≤
          G₀ ^ (j + 1) * (j.factorial : ℝ) := by
      intro j _hj
      have hMnonneg : 0 ≤ G₀ ^ (r + j + 1) * (r.factorial : ℝ) * (j.factorial : ℝ) := by
        positivity
      have hcs := hseries X.radius
        (G₀ ^ (r + j + 1) * (r.factorial : ℝ) * (j.factorial : ℝ))
        (fun κ => X.formal word sign n' π r j κ w) ζ X.radius_positive hMnonneg
        (fun κ => hG₀bound r j κ w hw) (fun i => (norm_le_pi_norm ζ i).trans hζ)
      rw [norm_div, Complex.norm_of_nonneg hfactor_pos.le]
      calc ‖chargeSeries (fun κ => X.formal word sign n' π r j κ w) ζ‖ / factor
          ≤ (Cseries * (G₀ ^ (r + j + 1) * (r.factorial : ℝ) * (j.factorial : ℝ))) / factor :=
            div_le_div_of_nonneg_right hcs hfactor_pos.le
        _ = G₀ ^ (j + 1) * (j.factorial : ℝ) := by
            rw [div_eq_iff hfactor_pos.ne']
            unfold factor
            have hexp : r + j + 1 = r + (j + 1) := by omega
            rw [hexp, pow_add]
            ring
    have hgev := norm_optimalGevreySum_le hG₀pos.le z hsmall
      (fun j => chargeSeries (fun κ => X.formal word sign n' π r j κ w) ζ / (factor : ℂ)) hcoeff
    have hscale :
        ∑ j ∈ Finset.range (binOrderInner X word sign n' p),
            chargeSeries (fun κ => X.formal word sign n' π r j κ w) ζ * z ^ j =
          (factor : ℂ) * ∑ j ∈ Finset.range (binOrderInner X word sign n' p),
            (chargeSeries (fun κ => X.formal word sign n' π r j κ w) ζ / (factor : ℂ)) * z ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, mul_div_cancel₀ _ hfactorC]
    calc ‖∑ j ∈ Finset.range (binOrderInner X word sign n' p),
          chargeSeries (fun κ => X.formal word sign n' π r j κ w) ζ * z ^ j‖
        = ‖(factor : ℂ) * ∑ j ∈ Finset.range (binOrderInner X word sign n' p),
            (chargeSeries (fun κ => X.formal word sign n' π r j κ w) ζ / (factor : ℂ)) * z ^ j‖ := by
          rw [hscale]
      _ = factor * ‖∑ j ∈ Finset.range (binOrderInner X word sign n' p),
            (chargeSeries (fun κ => X.formal word sign n' π r j κ w) ζ / (factor : ℂ)) * z ^ j‖ := by
          rw [norm_mul, Complex.norm_of_nonneg hfactor_pos.le]
      _ ≤ factor * (2 * G₀) := mul_le_mul_of_nonneg_left hgev hfactor_pos.le
      _ = (2 * Cseries) * G₀ ^ (r + 1) * (r.factorial : ℝ) := by
          unfold factor
          rw [pow_succ G₀ r]
          ring

end Hilbert16.AdditiveA
