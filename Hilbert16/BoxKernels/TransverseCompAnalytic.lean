import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.ProfileRootOfJoint
/-!
# Transverse composition along the profile root

Evaluating a joint analytic map along the graph of an analytic profile
root keeps analyticity: the endpoint snoc varies analytically through the
root in the last slot and through the identity in the profile slots. This
assembles the transverse function from its joint map and the root.
Source: 10-terminal.tex:199–218.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A joint analytic map along an analytic profile root stays analytic. -/
theorem transverse_comp_analytic
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε)
    (D : Space (N.profiles.count + 1) → ℝ)
    (w₀ : Space (N.profiles.count + 1))
    (hD : AnalyticAt ℝ D w₀)
    (R : Space N.profiles.count → ℝ)
    (Y₀ : Space N.profiles.count)
    (hR : AnalyticAt ℝ R Y₀)
    (hpt : (Fin.snoc Y₀ (R Y₀) : Space (N.profiles.count + 1)) = w₀) :
    AnalyticAt ℝ (fun Y : Space N.profiles.count =>
      D ((Fin.snoc Y (R Y) : Space (N.profiles.count + 1)))) Y₀ := by
  have hS : AnalyticAt ℝ (fun Y : Space N.profiles.count =>
      (Fin.snoc Y (R Y) : Space (N.profiles.count + 1))) Y₀ := by
    apply AnalyticAt.pi
    intro k
    refine Fin.lastCases ?_ ?_ k
    · simp only [Fin.snoc_last]
      simpa using hR
    · intro i
      simp only [Fin.snoc_castSucc]
      exact (ContinuousLinearMap.proj i : Space _ →L[ℝ] ℝ).analyticAt Y₀
  have hDw : AnalyticAt ℝ D ((fun Y : Space N.profiles.count =>
      (Fin.snoc Y (R Y) : Space (N.profiles.count + 1))) Y₀) := by
    have hbeta : ((fun Y : Space N.profiles.count =>
        (Fin.snoc Y (R Y) : Space (N.profiles.count + 1))) Y₀)
        = Fin.snoc Y₀ (R Y₀) := rfl
    rw [hbeta, hpt]
    exact hD
  exact AnalyticAt.comp (f := fun Y : Space N.profiles.count =>
      (Fin.snoc Y (R Y) : Space (N.profiles.count + 1))) (x := Y₀) hDw hS

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.transverse_comp_analytic
