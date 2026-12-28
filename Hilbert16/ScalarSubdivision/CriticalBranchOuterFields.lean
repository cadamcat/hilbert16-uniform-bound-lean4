import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchExtensions
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.CriticalBranchRemainders
import Hilbert16.ScalarSubdivision.OuterMonomialMargins
import Hilbert16.ScalarSubdivision.OuterTaylorFields
import Hilbert16.ScalarSubdivision.OuterTaylorJets
/-! # Outer monomial fields of full actual critical branches -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
  {B : UniformBoxForm P} {n : ℕ} {θ : ℝ}

namespace RegularCriticalBranch

/-- The full branch fixes the outer margins uniformly, before any lower
jet restrictions. The correction includes the constant coefficient with
its complete center drift. Source: 09-subdivision.tex:470–477. -/
theorem exists_outer_monomial_field (C : RegularCriticalBranch P B n θ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ δ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 0 < δ ∧ δ < B.radius / 4 ∧
      ∀ q ∈ C.center.base, ∃ E : ℂ → ℂ,
        AnalyticOnNhd ℂ E {z | z ≠ 0 ∧ ‖z‖ < B.radius} ∧
        (∀ z, z ≠ 0 → C.translatedExtension q z =
          (C.coefficient (n + 1) q : ℂ) * z ^ (n + 1) * (1 + E z)) ∧
        ∀ z, z ≠ 0 → ‖z‖ < δ → C.radius q ≤ ρ * ‖z‖ / 2 →
          ‖E z‖ + ‖z * deriv E z‖ < ε := by
  obtain ⟨ρ, δ, hρ, hρone, hδ, hδroom, hsmall⟩ :=
    exists_outer_monomial_margins (n + 1) B.radius_positive
      C.remainderConstant_positive.le hε
  refine ⟨ρ, δ, hρ, hρone, hδ, hδroom, fun q hq => ?_⟩
  obtain ⟨H, hH, hfield, hbound⟩ := C.exists_bounded_remainder hq
  let E := outerTaylorCorrection (C.coefficient (n + 1) q)
    (fun j : Fin (n + 1) => C.coefficient j.val q) H
  refine ⟨E, ?_, ?_, ?_⟩
  · intro z hz
    exact outerTaylorCorrection_analyticAt _ _
      (hH z (Metric.mem_ball.mpr (by simpa only [dist_zero_right] using hz.2))) hz.1
  · intro z hz
    exact outer_taylor_field_identity (C.coefficient · q) H (C.translatedExtension q)
      (C.coefficient_leading_ne_zero hq) hfield hz
  · intro z hz hzδ hscale
    have hb := outerTaylorCorrection_jet_bounds (C.coefficient (n + 1) q)
      (fun j : Fin (n + 1) => C.coefficient j.val q) B.radius_positive
      C.remainderConstant_positive.le hH hbound hρ.le hρone hz
      (hzδ.trans hδroom) hscale
    change ‖E z‖ + ‖z * deriv E z‖ ≤ _ at hb
    have hM := C.remainderConstant_positive
    exact hb.trans_lt (by nlinarith)

/-- A monomial identity for the translated extension is an identity of
the actual moving-center scalar chart. Source: 09-subdivision.tex:407–419. -/
theorem monomial_field_actual (C : RegularCriticalBranch P B n θ)
    {q : Space (a + 1)} {E : ℂ → ℂ}
    (hfield : ∀ z, z ≠ 0 → C.translatedExtension q z =
      (C.coefficient (n + 1) q : ℂ) * z ^ (n + 1) * (1 + E z))
    {x : Space (a + 2)} (hx : x ∈ P.region) (hqx : clockBasePoint P x = q)
    (hr : (C.positiveCenterPiece.coordinate x).2 ≠ 0) :
    C.positiveCenterPiece.scalar (fun j => x (Fin.castAdd 2 j))
        (C.positiveCenterPiece.coordinate x) =
      C.coefficient (n + 1) q * (C.positiveCenterPiece.coordinate x).2 ^ (n + 1) *
        (1 + (E (C.positiveCenterPiece.coordinate x).2).re) := by
  have hactual := C.translatedExtension_actual hx
  rw [hqx, hfield _ (by exact_mod_cast hr)] at hactual
  have hre := congrArg Complex.re hactual
  simpa only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    ← Complex.ofReal_pow, mul_zero, zero_mul, sub_zero, Complex.add_re,
    Complex.one_re, Complex.add_im, Complex.one_im, zero_add] using hre.symm

end RegularCriticalBranch

#print axioms RegularCriticalBranch.exists_outer_monomial_field
#print axioms RegularCriticalBranch.monomial_field_actual

end Hilbert16.ScalarSubdivision
