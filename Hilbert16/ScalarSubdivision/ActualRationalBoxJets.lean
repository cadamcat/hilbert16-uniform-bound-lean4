import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.PreparedRationalJetRegularity
import Hilbert16.ScalarSubdivision.RealHolomorphicJets
import Hilbert16.ScalarSubdivision.ScalarCoordinateDomains
import Hilbert16.ScalarSubdivision.ScalarJetBounds
import Hilbert16.ScalarSubdivision.ScalarStateJets
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.UniformBoxRealJets
/-! # State jets shared by actual rational fields and scalar boxes -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- The actual identities determine the same real field on an open state
interval, while the ordinary parameters and clock stay fixed.
Source: 09-subdivision.tex:355–363,384–401. -/
theorem ScaledRationalScalarData.box_extension_real_near
    (R : ScaledRationalScalarData P M q) (B : UniformBoxForm P)
    {x : Space (a + 2)} (hx : x ∈ P.region) :
    (fun t : ℝ => (B.extension (fun j => x (Fin.castAdd 2 j))
      (P.coordinate x).1 (t : ℂ)).re) =ᶠ[𝓝 (P.coordinate x).2]
      (fun t : ℝ => R.scale (clockBasePoint P x) *
        ((R.numerator (clockBasePoint P x)).eval t /
          (R.denominator (clockBasePoint P x)).eval t)) := by
  let p : Space a := fun j => x (Fin.castAdd 2 j)
  let τ : ℝ := (P.coordinate x).1
  have hy : Fin.snoc (Fin.snoc p τ) (P.coordinate x).2 ∈ scalarCoordinateDomain P := by
    simpa only [scalarCoordinateTuple_eq_snoc] using
      (show scalarCoordinateTuple P x ∈ scalarCoordinateDomain P from ⟨x, hx, rfl⟩)
  filter_upwards [(scalarCoordinateDomain_state_fiber_open P (Fin.snoc p τ)).mem_nhds hy]
    with t ht
  have ht' : Fin.append p (planeCoordinates (τ, t)) ∈ scalarCoordinateDomain P := by
    rwa [scalarStateTuple_eq]
  obtain ⟨w, hw, hcoord⟩ := (scalarCoordinateDomain_mem_iff P p (τ, t)).mp ht'
  have hbox := B.actual (Fin.append p (planeCoordinates w)) hw
  have hrat := R.actual (Fin.append p (planeCoordinates w)) hw
  have hclock : clockBasePoint P (Fin.append p (planeCoordinates w)) = clockBasePoint P x := by
    simp only [clockBasePoint_eq, Fin.append_left, hcoord]
    rfl
  rw [hclock] at hrat
  simp only [Fin.append_left, hcoord] at hbox hrat
  rw [hbox, Complex.ofReal_re, hrat]

/-- Every actual state jet retains the positive coefficient scale exactly.
Source: 09-subdivision.tex:355–363,384–401. -/
theorem ScaledRationalScalarData.boxRealJet_eq
    (R : ScaledRationalScalarData P M q) (B : UniformBoxForm P)
    {x : Space (a + 2)} (hx : x ∈ P.region) (k : ℕ) :
    boxRealJet B k (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 (P.coordinate x).2 =
      R.scale (clockBasePoint P x) *
        iteratedDeriv k (fun t : ℝ => (R.numerator (clockBasePoint P x)).eval t /
          (R.denominator (clockBasePoint P x)).eval t) (P.coordinate x).2 := by
  have hreal := real_iteratedDeriv_eq_complex_re
    (B.analytic (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1) k (P.coordinate x).2
    (by linarith [(B.estimates x hx).1, B.radius_positive])
  change _ = boxRealJet B k (fun j => x (Fin.castAdd 2 j))
    (P.coordinate x).1 (P.coordinate x).2 at hreal
  rw [← hreal, (R.box_extension_real_near B hx).iteratedDeriv_eq k,
    iteratedDeriv_const_mul_field]

theorem ScaledRationalScalarData.box_jet_norm_eq
    (R : ScaledRationalScalarData P M q) (B : UniformBoxForm P)
    {x : Space (a + 2)} (hx : x ∈ P.region) (k : ℕ) :
    ‖iteratedDeriv k (B.extension (fun j => x (Fin.castAdd 2 j))
      (P.coordinate x).1) ((P.coordinate x).2 : ℂ)‖ =
      R.scale (clockBasePoint P x) *
        |iteratedDeriv k (fun t : ℝ => (R.numerator (clockBasePoint P x)).eval t /
          (R.denominator (clockBasePoint P x)).eval t) (P.coordinate x).2| := by
  rw [← boxRealJet_abs_eq_norm B hx k
    (by linarith [(B.estimates x hx).1, B.radius_positive]), R.boxRealJet_eq B hx k,
    abs_mul, abs_of_pos (R.scale_positive x hx)]

#print axioms ScaledRationalScalarData.box_extension_real_near
#print axioms ScaledRationalScalarData.boxRealJet_eq
#print axioms ScaledRationalScalarData.box_jet_norm_eq

end Hilbert16.ScalarSubdivision
