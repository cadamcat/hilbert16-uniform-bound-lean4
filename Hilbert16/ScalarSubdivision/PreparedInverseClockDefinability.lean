import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.PhysicalRadiusCuts
import Hilbert16.ScalarSubdivision.ScaledPoleGeometry
/-! # Definable inverse prepared clocks on admitted bases -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

variable {a N : ℕ} {B C : Set (Space (a + 1))}
    {data : Fin N → Space (a + 1) → ℝ}

theorem PreparedFamily.originalClockPoint_parameter
    (Q : Hilbert16.Preparation.PreparedFamily C data) (v : Space (a + 1))
    (hv : PreparedFamily.originalClockPoint Q (Fin.init v) (v (Fin.last a)) ∈ C) :
    Fin.init v ∈ parameterBase C :=
  ⟨Q.center (Fin.init v) + Q.side * v (Fin.last a), hv⟩

theorem PreparedFamily.originalClockPoint_center_definable
    (Q : Hilbert16.Preparation.PreparedFamily C data) (hB : GloballySubanalytic B)
    (hbase : ∀ v ∈ B, PreparedFamily.originalClockPoint Q (Fin.init v) (v (Fin.last a)) ∈ C) :
    GloballySubanalyticOn B (fun v => Q.center (Fin.init v)) := by
  have h := globallySubanalyticOn_polynomial_preimage Q.centerDefinable
    (fun k => MvPolynomial.X k.castSucc)
  simp only [MvPolynomial.eval_X] at h
  exact globallySubanalyticOn_mono h hB
    (fun v hv => PreparedFamily.originalClockPoint_parameter Q v (hbase v hv))

theorem PreparedFamily.originalClockPoint_coefficient_definable
    (Q : Hilbert16.Preparation.PreparedFamily C data) (hB : GloballySubanalytic B)
    (hbase : ∀ v ∈ B, PreparedFamily.originalClockPoint Q (Fin.init v) (v (Fin.last a)) ∈ C)
    (k : Fin N) :
    GloballySubanalyticOn B (fun v => Q.coefficient k (Fin.init v)) := by
  have h := globallySubanalyticOn_polynomial_preimage (Q.coefficientDefinable k)
    (fun k => MvPolynomial.X k.castSucc)
  simp only [MvPolynomial.eval_X] at h
  exact globallySubanalyticOn_mono h hB
    (fun v hv => PreparedFamily.originalClockPoint_parameter Q v (hbase v hv))

/-- The tuple is pulled back on its true old-clock base, including the
parameter-only prepared center. Source: 09-subdivision.tex:78–105,278–289. -/
theorem PreparedFamily.originalClockPoint_definable
    (Q : Hilbert16.Preparation.PreparedFamily C data) (hB : GloballySubanalytic B)
    (hbase : ∀ v ∈ B, PreparedFamily.originalClockPoint Q (Fin.init v) (v (Fin.last a)) ∈ C)
    (k : Fin (a + 1)) :
    GloballySubanalyticOn B
      (fun v => PreparedFamily.originalClockPoint Q (Fin.init v) (v (Fin.last a)) k) := by
  refine Fin.lastCases ?_ (fun j => ?_) k
  · have ht : GloballySubanalyticOn B (fun v => v (Fin.last a)) := by
      simpa using globallySubanalytic_polynomialGraphOn hB (MvPolynomial.X (Fin.last a))
    simpa only [PreparedFamily.originalClockPoint, Fin.snoc_last] using
      globallySubanalyticOn_add (PreparedFamily.originalClockPoint_center_definable Q hB hbase)
        (globallySubanalyticOn_const_mul ht Q.side)
  · simpa only [PreparedFamily.originalClockPoint, Fin.snoc_castSucc, Fin.init, MvPolynomial.eval_X] using
      globallySubanalytic_polynomialGraphOn hB (MvPolynomial.X j.castSucc)

theorem PreparedFamily.originalClockPoint_scale_definable
    (Q : Hilbert16.Preparation.PreparedFamily C data) (hB : GloballySubanalytic B)
    (hbase : ∀ v ∈ B, PreparedFamily.originalClockPoint Q (Fin.init v) (v (Fin.last a)) ∈ C)
    (hpos : ∀ v ∈ B, 0 ≤ v (Fin.last a)) (k : Fin N) :
    GloballySubanalyticOn B (fun v => Q.coefficient k (Fin.init v) *
      Real.rpow (v (Fin.last a)) (Q.exponent k : ℝ)) := by
  have ht : GloballySubanalyticOn B (fun v => v (Fin.last a)) := by
    simpa using globallySubanalytic_polynomialGraphOn hB (MvPolynomial.X (Fin.last a))
  exact globallySubanalyticOn_mul (PreparedFamily.originalClockPoint_coefficient_definable Q hB hbase k)
    (globallySubanalyticOn_rpow_rat ht hpos (Q.exponent k))

#print axioms PreparedFamily.originalClockPoint_definable
#print axioms PreparedFamily.originalClockPoint_scale_definable

end Hilbert16.ScalarSubdivision
