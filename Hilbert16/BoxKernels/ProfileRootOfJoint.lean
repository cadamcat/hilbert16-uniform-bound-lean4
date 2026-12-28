import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.JointMovingRoot
/-!
# Analytic profile root from the joint root

The joint root ignores the clock slot, so fixing that slot descends it to
an analytic profile function with the same value at the center point. This
is the profile root the transverse setup differentiates.
Source: 10-terminal.tex:199–218.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A joint root analytic at a center descends to an analytic profile root. -/
theorem analytic_profile_root_of_joint
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε)
    (root : Space (N.profiles.count + 1) → ℝ)
    (w₀ : Space (N.profiles.count + 1))
    (hrootA : AnalyticAt ℝ root w₀)
    (Y₀ : Space N.profiles.count) (z₀ : ℝ)
    (hpt : (Fin.snoc Y₀ z₀ : Space (N.profiles.count + 1)) = w₀) :
    AnalyticAt ℝ (fun Y : Space N.profiles.count => root ((Fin.snoc Y z₀ : Space (N.profiles.count + 1)))) Y₀ ∧
      (fun Y : Space N.profiles.count => root ((Fin.snoc Y z₀ : Space (N.profiles.count + 1)))) Y₀ = root w₀ := by
  have hS : AnalyticAt ℝ (fun Y : Space N.profiles.count => (Fin.snoc Y z₀ : Space (N.profiles.count + 1))) Y₀ := by
    apply AnalyticAt.pi
    intro k
    refine Fin.lastCases ?_ ?_ k
    · simp only [Fin.snoc_last]
      exact analyticAt_const
    · intro i
      simp only [Fin.snoc_castSucc]
      exact (ContinuousLinearMap.proj i : Space _ →L[ℝ] ℝ).analyticAt Y₀
  have hc : AnalyticAt ℝ root ((Fin.snoc Y₀ z₀ : Space (N.profiles.count + 1))) := by
    rw [hpt]
    exact hrootA
  have hR : AnalyticAt ℝ (fun Y : Space N.profiles.count => root ((Fin.snoc Y z₀ : Space (N.profiles.count + 1)))) Y₀ :=
    AnalyticAt.comp (f := fun Y : Space N.profiles.count =>
        (Fin.snoc Y z₀ : Space (N.profiles.count + 1))) (x := Y₀) hc hS
  refine ⟨hR, ?_⟩
  show root ((Fin.snoc Y₀ z₀ : Space (N.profiles.count + 1))) = root w₀
  rw [hpt]

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.analytic_profile_root_of_joint
