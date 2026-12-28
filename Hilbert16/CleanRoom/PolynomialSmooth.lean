import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ArgumentRemainder
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RawTaylorRepresentatives
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.CleanRoom.PolynomialErrors
/-! # Smoothness of the regular Taylor polynomial at the independent inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Set Hilbert16.Blueprint Hilbert16.AnalyticOperations Hilbert16.AnalyticOperations.ArgumentTaylor

/-- Smoothness is needed only at the outer tuple to differentiate
the finite sum. The increment itself need not lie in the domain
of the analytic operation.
Source: `04-calculus.tex:95–109,632–652`. -/
theorem polynomial_smooth {s d : ℕ} {U : Set (ComplexSpace s)}
    {V : Set (ComplexSpace d)} {f : ComplexSpace s → ℂ} (hol : AnalyticOnNhd ℂ f U)
    {Y G : ComplexSpace d → ComplexSpace s}
    (sy : ContDiffOn ℝ (⊤ : ℕ∞) Y V) (sg : ContDiffOn ℝ (⊤ : ℕ∞) G V)
    (maps : MapsTo Y V U) (p : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => polynomial p f (Y x) (G x)) V := by
  unfold polynomial
  refine ContDiffOn.sum fun l _ => contDiffOn_const.mul (ContDiffOn.sum fun color _ => ?_)
  have analytic := analyticCoordinateJet_on (List.ofFn color) hol
  have sm : ContDiffOn ℝ (⊤ : ℕ∞) (analyticCoordinateJet (List.ofFn color) f) U :=
    (analytic.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace
  exact (sm.comp sy maps).mul (contDiffOn_prod fun i _ => contDiffOn_pi.mp sg (color i))

#print axioms polynomial_smooth

end Hilbert16.CleanRoom.Calculation
