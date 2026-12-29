import Hilbert16.OrdinaryPacketPackages.Passive.ProfiledValues
namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint Filter
open scoped Topology

private theorem profiled_fderiv_smul (f : ℝ → ℂ) (c : ℂ) (x : ℝ) :
    fderiv ℝ (fun y => c • f y) x = c • fderiv ℝ f x := by
  by_cases hc : c = 0
  · subst c
    rw [show (fun y : ℝ => (0 : ℂ) • f y) = fun _ => (0 : ℂ) from by ext; simp]
    change fderiv ℝ (Function.const ℝ (0 : ℂ)) x = _
    rw [fderiv_const]
    exact (zero_smul ℂ (fderiv ℝ f x)).symm
  · by_cases hf : DifferentiableAt ℝ f x
    · exact fderiv_const_smul hf c
    · have hnot : ¬DifferentiableAt ℝ (fun y => c • f y) x := by
        intro h
        have h' := h.const_smul c⁻¹
        have heq : (fun y : ℝ => c⁻¹ • (c • f y)) = f := by
          ext y; change c⁻¹ * (c * f y) = f y; rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
        exact hf (heq ▸ h')
      rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hnot]
      change (0 : ℝ →L[ℝ] ℂ) = c • (0 : ℝ →L[ℝ] ℂ)
      exact ContinuousLinearMap.ext (fun y => by simp)
private theorem profiled_realJet_succ (n : ℕ) (f : ℝ → ℂ) :
    realJet (n + 1) f = deriv (realJet n f) := Function.iterate_succ_apply' deriv n f
/-- Every real affine profile jet retains the scalar jet, including order zero.
Source: 04-calculus.tex:725–729,746–784. -/
theorem profiled_realJet_affine (f : ℝ → ℂ) (c d : ℂ) :
    ∀ n u, realJet n (fun v => c + d • f v) u = (if n = 0 then c else 0) + d • realJet n f u := by
  intro n
  induction n with
  | zero => intro u; simp [realJet]
  | succ n ih =>
    intro u
    have hlocal : (fun v => realJet n (fun w => c + d • f w) v) =ᶠ[𝓝 u]
        fun v => (if n = 0 then c else 0) + d • realJet n f v := Filter.Eventually.of_forall ih
    have hderiv : deriv (fun v => (if n = 0 then c else 0) + d • realJet n f v) u =
        d • deriv (realJet n f) u := by
      change (fderiv ℝ (fun v => (if n = 0 then c else 0) + d • realJet n f v) u) 1 = _
      rw [fderiv_const_add, profiled_fderiv_smul]
      simp
    calc
      realJet (n + 1) (fun v => c + d • f v) u = deriv (realJet n (fun v => c + d • f v)) u :=
        congrFun (profiled_realJet_succ n (fun v => c + d • f v)) u
      _ = deriv (fun v => (if n = 0 then c else 0) + d • realJet n f v) u := hlocal.deriv_eq
      _ = d • deriv (realJet n f) u := hderiv
      _ = (if n + 1 = 0 then c else 0) + d • realJet (n + 1) f u := by
        rw [profiled_realJet_succ]; simp
/-- A finite Taylor polynomial commutes with the fixed affine profile map.
Source: 04-calculus.tex:725–729,746–784. -/
theorem profiled_realTaylor_affine (M : ℕ) (f : ℝ → ℂ) (c d : ℂ)
    (u v : ℝ) : realTaylor M (fun w => c + d • f w) u v = c + d • realTaylor M f u v := by
  classical
  let coeff : ℕ → ℂ := fun h => (Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ)
  have hconstant : ∑ h ∈ Finset.range (M + 1), coeff h * (if h = 0 then c else 0) = c := by
    rw [Finset.sum_eq_single 0 (by
      intro h hh hne
      simp [hne]) (by simp)]
    simp [coeff]
  unfold realTaylor
  calc
    (∑ h ∈ Finset.range (M + 1),
        (Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * realJet h (fun w => c + d • f w) u) =
      ∑ h ∈ Finset.range (M + 1),
        ((Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * (if h = 0 then c else 0) +
          (Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * (d • realJet h f u)) := by
        apply Finset.sum_congr rfl
        intro h hh
        rw [profiled_realJet_affine]
        simp only [mul_add]
    _ = c + d • ∑ h ∈ Finset.range (M + 1),
        (Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * realJet h f u := by
        rw [Finset.sum_add_distrib]
        have hconstant' : ∑ h ∈ Finset.range (M + 1),
            (Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * (if h = 0 then c else 0) = c := by
          simpa [coeff] using hconstant
        rw [hconstant']
        congr 1
        calc
          (∑ h ∈ Finset.range (M + 1),
              (Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * (d • realJet h f u)) =
            ∑ h ∈ Finset.range (M + 1), d *
              ((Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * realJet h f u) := by
                apply Finset.sum_congr rfl
                intro h hh
                simp [smul_eq_mul]
                ring
          _ = d * ∑ h ∈ Finset.range (M + 1),
              (Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * realJet h f u := by
                rw [Finset.mul_sum]
          _ = d • ∑ h ∈ Finset.range (M + 1),
              (Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * realJet h f u := by
                rw [smul_eq_mul]

end Hilbert16.OrdinaryPacketPackages
