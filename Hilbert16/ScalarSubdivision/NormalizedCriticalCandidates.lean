import Hilbert16.Blueprint.Interfaces.AnalyticCellRefinement
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.AnalyticGraphs
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.RationalBoxRealRoom
import Hilbert16.ScalarSubdivision.RationalCriticalRootGraphs
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.UniformBoxRealJets
/-! # Complete normalized critical candidates for actual scalar boxes -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic AnalyticCellRefinement)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {R : RationalScalarData P M q} {ρ : ℝ}

theorem RationalDiskData.normalizedData_real_denominator_ne (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    {v : Space (a + 1)} (hv : v ∈ D.base) {s : ℝ} (hs : |s| < 2 * ρ) :
    ((D.normalizedData hN).denominator v).eval s ≠ 0 := by
  have hcomplex := D.denominator_regular v hv (s : ℂ)
    (show (s : ℂ) ∈ Metric.ball 0 (2 * ρ) by
      simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hs)
  have heval : (R.denominator v).eval₂ Complex.ofRealHom (s : ℂ) =
      (((R.denominator v).eval s : ℝ) : ℂ) := by
    change (R.denominator v).eval₂ Complex.ofRealHom (Complex.ofRealHom s) = _
    rw [Polynomial.eval₂_at_apply]
    rfl
  have hraw : (R.denominator v).eval s ≠ 0 := by
    intro hz
    exact hcomplex (by rw [heval, hz, Complex.ofReal_zero])
  change (Polynomial.C (((R.denominator v).eval 0)⁻¹) * R.denominator v).eval s ≠ 0
  rw [Polynomial.eval_mul, Polynomial.eval_C]
  exact mul_ne_zero (inv_ne_zero (D.denominator_center_ne hv)) hraw

theorem RationalDiskData.normalizedCriticalRootGraphs_of_refinement
    (hRefine : AnalyticCellRefinement) (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    {C : Set (Space (a + 1))} (hC : GloballySubanalytic C) (hR : R.DefinableOn C) (k : ℕ) :
    Nonempty (FiniteAnalyticGraphs (rationalCriticalRootSet C
      (D.normalizedData hN).numerator (D.normalizedData hN).denominator k)) := by
  have hdef := D.normalizedData_definable hN hC hR
  exact rationalCriticalRootGraphs_of_refinement hRefine hC hdef.1 hdef.2.1
    (D.normalizedData hN).numerator_degree (D.normalizedData hN).denominator_degree k

/-- The finite candidate family is fixed on the whole coefficient base
before any lower-jet or displacement cutoff is chosen.
Source: 09-subdivision.tex:403–419,433–465. -/
theorem RationalDiskData.normalizedCriticalRootGraphs (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    {C : Set (Space (a + 1))} (hC : GloballySubanalytic C) (hR : R.DefinableOn C) (k : ℕ) :
    Nonempty (FiniteAnalyticGraphs (rationalCriticalRootSet C
      (D.normalizedData hN).numerator (D.normalizedData hN).denominator k)) :=
  D.normalizedCriticalRootGraphs_of_refinement Packages.analytic_cell_refinement hN hC hR k

/-- Every regular root of the actual box in the common larger real room
lies on the fixed rational candidate family, even when that root is
outside the physical coordinate image. Source: 09-subdivision.tex:403–419. -/
theorem RationalDiskData.box_critical_candidate_covered (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (B : UniformBoxForm P) {C : Set (Space (a + 1))} (k : ℕ)
    (G : FiniteAnalyticGraphs (rationalCriticalRootSet C
      (D.normalizedData hN).numerator (D.normalizedData hN).denominator k))
    {x : Space (a + 2)} (hx : x ∈ P.region) (hC : clockBasePoint P x ∈ C)
    {s : ℝ} (hs : |s| < 2 * min ρ B.radius)
    (hzero : boxRealJet B k (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 s = 0)
    (hnext : boxRealJet B (k + 1) (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 s ≠ 0) :
    ∃ j, clockBasePoint P x ∈ G.base j ∧ s = G.function j (clockBasePoint P x) := by
  apply (G.covers (clockBasePoint P x) s).mp
  apply (rationalCriticalRootSet_mem_iff _ _ _ _ _ _).mpr
  have hscale := (D.normalizedData hN).scale_positive x hx
  refine ⟨hC, D.normalizedData_real_denominator_ne hN (D.base_actual x hx)
    (hs.trans_le (by nlinarith [min_le_left ρ B.radius])), ?_, ?_⟩
  · rw [D.normalized_boxRealJet_eq_on_room hN B hx hs k] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hscale)
  · intro h
    apply hnext
    rw [D.normalized_boxRealJet_eq_on_room hN B hx hs (k + 1), h, mul_zero]

#print axioms RationalDiskData.normalizedData_real_denominator_ne
#print axioms RationalDiskData.normalizedCriticalRootGraphs_of_refinement
#print axioms RationalDiskData.normalizedCriticalRootGraphs
#print axioms RationalDiskData.box_critical_candidate_covered

end Hilbert16.ScalarSubdivision
