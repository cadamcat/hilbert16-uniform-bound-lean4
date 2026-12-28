import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.CauchyJetBounds
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockDerivatives
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.DefinableBoxScales
import Hilbert16.ScalarSubdivision.ScalarCoordinateDomains
import Hilbert16.ScalarSubdivision.ScalarJetBounds
/-! # Taylor coefficient bounds inherited from an absolute analytic disk bound -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
  {B : UniformBoxForm P} {n : ℕ} {θ M : ℝ}

namespace RegularCriticalBranch

/-- An inherited absolute disk bound controls the next leading Taylor
coefficient at every actual critical center.
Source: 09-subdivision.tex:527–541. -/
theorem leading_coefficient_le_of_absolute (C : RegularCriticalBranch P B n θ)
    (hbound : ∀ x ∈ P.region, ∀ z ∈ Metric.ball (0 : ℂ) (2 * B.radius),
      ‖B.extension (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 z‖ ≤ M)
    {q : Space (a + 1)} (hq : q ∈ C.center.base) :
    |C.coefficient (n + 1) q| ≤ M / (B.radius / 4) ^ (n + 1) := by
  obtain ⟨t, x, hx, hxy⟩ := C.clock_domain q hq
  have hp := congrArg (fun y : Space (a + 2) => Fin.init (Fin.init y)) hxy
  have ht := congrArg (fun y : Space (a + 2) => (Fin.init y) (Fin.last a)) hxy
  simp only [scalarCoordinateTuple_eq_snoc, Fin.init_snoc, Fin.snoc_last] at hp ht
  have hboundq : ∀ z ∈ Metric.ball (0 : ℂ) (2 * B.radius),
      ‖B.extension (Fin.init q) (q (Fin.last a)) z‖ ≤ M := by
    intro z hz
    rw [← hp, ← ht]
    exact hbound x hx z hz
  have hcenter := C.center_room q hq
  have hnorm : ‖(C.center.center q : ℂ)‖ ≤ 3 * B.radius / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith [B.radius_positive]
  have hjet := cauchy_inner_jet_bound B.radius_positive (B.analytic _ _) hboundq hnorm (n + 1)
  have hre : |C.jet (n + 1) q| ≤
      (n + 1).factorial * M / (B.radius / 4) ^ (n + 1) := by
    rw [C.jet_eq_extension hq]
    exact (Complex.abs_re_le_norm _).trans hjet
  have hfac : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast Nat.factorial_pos (n + 1)
  simp only [coefficient, if_neg (Nat.succ_ne_zero n), abs_div,
    abs_of_pos hfac]
  apply (div_le_div_of_nonneg_right hre hfac.le).trans_eq
  field_simp

end RegularCriticalBranch

#print axioms RegularCriticalBranch.leading_coefficient_le_of_absolute

end Hilbert16.ScalarSubdivision
