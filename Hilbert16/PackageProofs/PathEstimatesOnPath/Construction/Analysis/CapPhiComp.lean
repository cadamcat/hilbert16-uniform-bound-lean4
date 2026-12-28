import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.CapPhiBound
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.CapPhiCauchy
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.EntireCapDefs
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.VertCalc
noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Set
open Filter Metric
open scoped ContDiff

private theorem capPhi_differentiable_aux : Differentiable ℂ capPhi := by
  have h : DifferentiableOn ℂ (fun z : ℂ => 1 - Complex.exp (-z)) univ := by
    fun_prop
  have h' := (Complex.differentiableOn_dslope (f := fun z : ℂ => 1 - Complex.exp (-z))
    (s := univ) (c := 0) univ_mem).2 h
  exact differentiableOn_univ.mp (by simpa [capPhi] using h')

private theorem norm_capPhi_le_aux {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖capPhi z‖ ≤ 2 := by
  by_cases hz0 : z = 0
  · subst z
    rw [capPhi, dslope_same]
    have hderiv : deriv (fun z : ℂ => 1 - Complex.exp (-z)) 0 = 1 := by
      rw [deriv_const_sub, deriv_comp_neg]
      simp
    rw [hderiv]
    norm_num
  · have hform : capPhi z = (1 - Complex.exp (-z)) / z := by
      rw [capPhi, dslope_of_ne _ hz0, slope_def_field]
      simp
    rw [hform]
    have hExp : ‖Complex.exp (-z) - 1‖ ≤ 2 * ‖z‖ := by
      have h := Complex.norm_exp_sub_one_le (x := -z) (by simpa using hz)
      simpa using h
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    calc
      ‖(1 - Complex.exp (-z)) / z‖ = ‖Complex.exp (-z) - 1‖ / ‖z‖ := by
        rw [norm_div, norm_sub_rev]
      _ ≤ (2 * ‖z‖) / ‖z‖ := div_le_div_of_nonneg_right hExp (norm_nonneg _)
      _ = 2 := by field_simp [hzpos.ne']

private theorem norm_iteratedDeriv_capPhi_le_aux {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (i : ℕ) :
    ‖iteratedDeriv i capPhi z‖ ≤ (i.factorial : ℝ) * 2 * 2 ^ i := by
  have hdiff : Differentiable ℂ capPhi := capPhi_differentiable_aux
  have hdc : DiffContOnCl ℂ capPhi (ball z (1 / 2 : ℝ)) := hdiff.diffContOnCl
  have hbound : ∀ ξ ∈ sphere z (1 / 2 : ℝ), ‖capPhi ξ‖ ≤ 2 := by
    intro ξ hξ
    have hdist : ‖ξ - z‖ = (1 / 2 : ℝ) := by
      simpa only [mem_sphere_iff_norm] using hξ
    have hξnorm : ‖ξ‖ ≤ 1 := by
      calc
        ‖ξ‖ = ‖(ξ - z) + z‖ := by congr 1; abel
        _ ≤ ‖ξ - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ 1 / 2 + 1 / 2 := add_le_add hdist.le hz
        _ = 1 := by norm_num
    exact norm_capPhi_le_aux hξnorm
  calc
    ‖iteratedDeriv i capPhi z‖ ≤ (i.factorial : ℝ) * 2 / (1 / 2 : ℝ) ^ i :=
      Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i (by norm_num) hdc hbound
    _ = (i.factorial : ℝ) * 2 * 2 ^ i := by
      have hp : ((1 / 2 : ℝ) ^ i)⁻¹ = (2 : ℝ) ^ i := by
        rw [← inv_pow]
        norm_num
      rw [div_eq_mul_inv, hp]

/- Proof sketch. Faà di Bruno bound `norm_iteratedFDerivWithin_comp_le` over `𝕜 = ℝ` with
`g = capPhi` (ℝ-smooth: `capPhi_differentiable.contDiff.restrict_scalars ℝ`, on `t = univ`),
`f = ζ` on `s = U` (open, `hU.uniqueDiffOn`), `C = n! * 2 * 2^n`. Conversions:
`iteratedFDerivWithin_of_isOpen hU` and `norm_iteratedFDeriv_eq_norm_iteratedDeriv` for the real
variable; for `capPhi` at `ζ w`, `ContDiffAt.restrictScalars_iteratedFDeriv` (the ℝ-derivative is
the restriction of the ℂ-derivative), `ContinuousMultilinearMap.norm_restrictScalars`,
`norm_iteratedFDeriv_eq_norm_iteratedDeriv` over ℂ and `norm_iteratedDeriv_capPhi_le` with
`i! ≤ n!`, `2^i ≤ 2^n` for `i ≤ n`. Finally `iteratedDerivWithin`/`iteratedDeriv` agree on the open
set (`iteratedDerivWithin_of_isOpen`). -/
/-- Derivatives of `φ ∘ ζ` along a smooth curve staying in the disc of radius `1/2`. -/
theorem norm_iteratedDeriv_capPhi_comp_le {U : Set ℝ} (hU : IsOpen U) {ζ : ℝ → ℂ} (hζ : VSm ζ U)
    {w : ℝ} (hw : w ∈ U) (hζw : ‖ζ w‖ ≤ 1 / 2) (n : ℕ) {D : ℝ}
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedDeriv i ζ w‖ ≤ D ^ i) :
    ‖iteratedDeriv n (fun v => capPhi (ζ v)) w‖ ≤
      (n.factorial : ℝ) * ((n.factorial : ℝ) * 2 * 2 ^ n) * D ^ n := by
  let C : ℝ := (n.factorial : ℝ) * 2 * 2 ^ n
  have hφC : ContDiff ℂ ⊤ capPhi := capPhi_differentiable_aux.contDiff
  have hφR : ContDiff ℝ ⊤ capPhi := hφC.restrict_scalars ℝ
  have hC : ∀ i, i ≤ n →
      ‖iteratedFDerivWithin ℝ i capPhi univ (ζ w)‖ ≤ C := by
    intro i hi
    rw [iteratedFDerivWithin_univ]
    have hφAt : ContDiffAt ℂ i capPhi (ζ w) :=
      hφC.contDiffAt.of_le (by simp)
    have hrestrict := hφAt.restrictScalars_iteratedFDeriv (𝕜 := ℝ)
    have hnorm :
        ‖iteratedFDeriv ℝ i capPhi (ζ w)‖ =
          ‖iteratedFDeriv ℂ i capPhi (ζ w)‖ := by
      rw [← hrestrict]
      simp [Function.comp_apply]
    rw [hnorm, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    calc
      ‖iteratedDeriv i capPhi (ζ w)‖ ≤ (i.factorial : ℝ) * 2 * 2 ^ i :=
        norm_iteratedDeriv_capPhi_le_aux hζw i
      _ ≤ C := by
        dsimp [C]
        have hfac : (i.factorial : ℝ) ≤ (n.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le hi
        have hpow : (2 : ℝ) ^ i ≤ 2 ^ n :=
          pow_le_pow_right₀ (by norm_num) hi
        calc
          (i.factorial : ℝ) * 2 * 2 ^ i ≤
              (n.factorial : ℝ) * 2 * 2 ^ i := by gcongr
          _ ≤ (n.factorial : ℝ) * 2 * 2 ^ n := by gcongr
  have hD' : ∀ i, 1 ≤ i → i ≤ n →
      ‖iteratedFDerivWithin ℝ i ζ U w‖ ≤ D ^ i := by
    intro i hi hni
    rw [iteratedFDerivWithin_of_isOpen i hU hw, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hD i hi hni
  have hζsmooth : ContDiffOn ℝ ∞ ζ U := contDiffOn_infty.2 hζ
  have hcomp := norm_iteratedFDerivWithin_comp_le
    (g := capPhi) (f := ζ) (s := U) (t := univ) (n := n) (N := ∞)
    (hφR.of_le le_top).contDiffOn hζsmooth (by simp) uniqueDiffOn_univ hU.uniqueDiffOn
    (by intro x hx; exact mem_univ _) hw hC hD'
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    ← iteratedFDerivWithin_of_isOpen n hU hw]
  change ‖iteratedFDerivWithin ℝ n (capPhi ∘ ζ) U w‖ ≤ _
  simpa [C, mul_assoc] using hcomp

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis
