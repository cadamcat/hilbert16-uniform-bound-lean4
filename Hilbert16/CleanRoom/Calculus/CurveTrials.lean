import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Pending.BackgroundImaginarySlope
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CurvePath
import Hilbert16.CleanRoom.Calculus.OwnPathEstimates
import Hilbert16.CleanRoom.Calculus.TrialPathEstimates
import Hilbert16.PackageProofs.PathEstimates.Construction.TaylorPoly
/-! # The Taylor determination of a curve path at its columns

The Taylor determination of a curve path is regular at every real column at which the real background has bounded
jets, and its antiholomorphic defect is of the size of the height wherever the next jet is bounded.
Source: `02-flags.tex:338–364`; `04-calculus.tex:46–57,110–127,795–812`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open Hilbert16.PackageProofs.PathEstimates
open scoped ContDiff Topology

variable {m k : ℕ} {F : FlagSignature m k} {old : FreePath F} {rules : FollowsFreeRules old} {g : ℝ → Space m}
  {smooth : ContDiff ℝ ∞ g}

theorem curveDetermination_background (N : ℕ) (z : ℂ) (l : Fin m) :
    (curveDetermination old rules g smooth N).background z l = realTaylor N (fun t => (g t l : ℂ)) z.re z.im := rfl

theorem curveDetermination_domain (N : ℕ) : (curveDetermination old rules g smooth N).domain = univ := rfl

/-- The Taylor determination of a curve path is regular at a column where the real background has bounded jets.
Source: `02-flags.tex:338–364`; `04-calculus.tex:46–57,141–173`. -/
theorem curveDetermination_trial {N : ℕ} (one : 1 ≤ N) {t M : ℝ}
    (bound : ∀ l h, h ≤ N → ‖realJet h (fun u => (g u l : ℂ)) t‖ ≤ M) :
    TrialBackground (curvePath old rules g smooth) (curveDetermination old rules g smooth N) t
      ((N + 1) * M) 1 := by
  have vertical (l : Fin m) : (fun w : ℝ =>
      (curveDetermination old rules g smooth N).background ((t : ℂ) + Complex.I * (w : ℂ)) l) =
      realTaylor N (fun u => (g u l : ℂ)) t := by
    funext w
    rw [curveDetermination_background]
    simp
  refine ⟨fun _ _ => mem_univ _, fun l w hw r _ _ => ?_, fun l => ?_, fun l => ?_⟩
  · rw [vertical l]
    have h := norm_realJet_realTaylor_le N (fun u => (g u l : ℂ)) t r
      (abs_le.mpr ⟨hw.1.le, hw.2.le⟩) (fun h small => bound l h small)
    rwa [realJet, ← iteratedDeriv_eq_iterate] at h
  · rw [curveDetermination_background]
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    exact realTaylor_zero _ _ _
  · rw [vertical l]
    have h := deriv_realTaylor_zero N one (fun u => (g u l : ℂ)) t
    simp only [realJet, Function.iterate_one] at h
    rw [h]
    congr 1
    have d : HasDerivAt (fun u => (curvePath old rules g smooth).referenceBackground u l)
        (deriv (fun u => (curvePath old rules g smooth).referenceBackground u l) t) t :=
      (((contDiff_pi.mp (curvePath old rules g smooth).referenceBackground_smooth l).differentiable
        (by simp)) t).hasDerivAt
    exact d.ofReal_comp.deriv

/-- The defect of the Taylor determination of a curve path is of the size of the height where the next real jet is
bounded. Source: `02-flags.tex:338–364`; `04-calculus.tex:46–57,110–127`. -/
theorem curveDetermination_defect {N : ℕ} (one : 1 ≤ N) {s M : ℝ}
    (bound : ∀ t, s < t → ∀ l, ‖realJet (N + 1) (fun u => (g u l : ℂ)) t‖ ≤ M) (l : Fin m) :
    ∃ c : ℝ, ∀ z ∈ {z : ℂ | s < z.re ∧ |z.im| < 1},
      ‖fderiv ℝ (fun w => (curveDetermination old rules g smooth N).background w l) z 1 +
        Complex.I * fderiv ℝ (fun w => (curveDetermination old rules g smooth N).background w l) z Complex.I‖ ≤
          c * |z.im| := by
  refine ⟨max M 0, fun z ⟨cut, thin⟩ => ?_⟩
  have smoothL : ContDiff ℝ ∞ (fun u => (g u l : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_pi.mp smooth l)
  obtain ⟨L, der, defect⟩ := realTaylor_defect smoothL z N
  have same : fderiv ℝ (fun w => (curveDetermination old rules g smooth N).background w l) z = L := der.fderiv
  rw [same, defect, norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_natCast]
  have jet := (bound z.re cut l).trans (le_max_left M 0)
  have fact : (1 : ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_pos _
  have power : |z.im| ^ N ≤ |z.im| := by
    calc |z.im| ^ N ≤ |z.im| ^ 1 := pow_le_pow_of_le_one (abs_nonneg _) thin.le one
      _ = _ := pow_one _
  calc _ ≤ |z.im| ^ N * max M 0 :=
        mul_le_mul (div_le_self (by positivity) fact) jet (norm_nonneg _) (by positivity)
    _ ≤ |z.im| * max M 0 := mul_le_mul_of_nonneg_right power (le_max_right _ _)
    _ = _ := mul_comm _ _

#print axioms curveDetermination_trial
#print axioms curveDetermination_defect

end Hilbert16.CleanRoom
