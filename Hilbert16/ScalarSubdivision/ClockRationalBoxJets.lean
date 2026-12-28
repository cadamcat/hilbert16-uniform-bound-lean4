import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.DefinableBoxScales
import Hilbert16.ScalarSubdivision.RationalBoxRealRoom
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.ScalarCoordinateDomains
import Hilbert16.ScalarSubdivision.ScalarJetBounds
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.UniformBoxRealJets
/-! # Rational box jets over the actual clock domain -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {R : RationalScalarData P M q} {ρ : ℝ}

theorem clockBasePoint_eq_of_scalarCoordinateTuple {x : Space (a + 2)}
    {v : Space (a + 1)} {t : ℝ} (hxy : scalarCoordinateTuple P x = Fin.snoc v t) :
    clockBasePoint P x = v := by
  rw [clockBasePoint_eq]
  simpa only [scalarCoordinateTuple_eq_snoc, Fin.init_snoc] using congrArg Fin.init hxy

theorem RationalDiskData.clockDomain_subset_base (D : RationalDiskData R ρ) :
    scalarClockDomain P ⊆ D.base := by
  rintro v ⟨t, x, hx, hxy⟩
  rw [← clockBasePoint_eq_of_scalarCoordinateTuple hxy]
  exact D.base_actual x hx

/-- A clock-domain witness supplies the box/rational jet identity on
the whole common real state room without a physical witness for the
tested state. Source: 09-subdivision.tex:403–419,433–465. -/
theorem RationalDiskData.normalized_boxRealJet_eq_on_clockDomain (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (B : UniformBoxForm P) {v : Space (a + 1)} (hv : v ∈ scalarClockDomain P)
    {s : ℝ} (hs : |s| < 2 * min ρ B.radius) (k : ℕ) :
    boxRealJet B k (Fin.init v) (v (Fin.last a)) s =
      (D.normalizedData hN).scale v *
        iteratedDeriv k (fun t : ℝ => ((D.normalizedData hN).numerator v).eval t /
          ((D.normalizedData hN).denominator v).eval t) s := by
  obtain ⟨t, x, hx, hxy⟩ := hv
  have hbase := clockBasePoint_eq_of_scalarCoordinateTuple hxy
  have hp : (fun j => x (Fin.castAdd 2 j)) = Fin.init v := by
    rw [← hbase, clockBasePoint_eq, Fin.init_snoc]
  have ht : (P.coordinate x).1 = v (Fin.last a) := by
    rw [← hbase, clockBasePoint_eq, Fin.snoc_last]
  simpa only [hbase, hp, ht] using D.normalized_boxRealJet_eq_on_room hN B hx hs k

#print axioms clockBasePoint_eq_of_scalarCoordinateTuple
#print axioms RationalDiskData.clockDomain_subset_base
#print axioms RationalDiskData.normalized_boxRealJet_eq_on_clockDomain

end Hilbert16.ScalarSubdivision
