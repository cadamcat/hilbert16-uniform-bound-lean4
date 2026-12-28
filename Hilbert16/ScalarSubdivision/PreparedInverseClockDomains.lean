import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.PhysicalRadiusCuts
import Hilbert16.ScalarSubdivision.PreparedInverseClockDefinability
import Hilbert16.ScalarSubdivision.ReclockedRationalData
/-! # Actual inverse domains of prepared clocks -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

variable {a N : ℕ} {C : Set (Space (a + 1))}
    {f : Fin N → Space (a + 1) → ℝ}

/-- Pulling back the prepared cell forces the parameter into the true
domain of its center. No extension of that center outside its parameter
base is needed. Source: 09-subdivision.tex:78–105,466–470. -/
theorem PreparedFamily.previousClockBase_preimage_definable
    (Q : PreparedFamily C f) (hC : GloballySubanalytic C) :
    GloballySubanalytic (previousClockBase Q.center Q.side ⁻¹' C) := by
  let W : Set (Space (a + 1)) := {v | Fin.init v ∈ parameterBase C}
  have hW : GloballySubanalytic W := by
    have hbase : GloballySubanalytic (parameterBase C) := hC.projection
    simpa only [W, MvPolynomial.eval_X, Fin.init_def] using
      hbase.polynomialPreimage (fun i => MvPolynomial.X i.castSucc)
  have hc : GloballySubanalyticOn W (fun v => Q.center (Fin.init v)) := by
    simpa only [W, MvPolynomial.eval_X, Fin.init_def] using
      globallySubanalyticOn_polynomial_preimage Q.centerDefinable
        (fun i => MvPolynomial.X i.castSucc)
  have htuple (j : Fin (a + 1)) :
      GloballySubanalyticOn W (fun v => previousClockBase Q.center Q.side v j) := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have ht : GloballySubanalyticOn W (fun v => v (Fin.last a)) := by
        simpa using globallySubanalytic_polynomialGraphOn hW (MvPolynomial.X (Fin.last a))
      simpa only [previousClockBase, Fin.snoc_last] using
        globallySubanalyticOn_add hc (globallySubanalyticOn_const_mul ht Q.side)
    · simpa only [previousClockBase, Fin.snoc_castSucc, Fin.init, MvPolynomial.eval_X] using
        globallySubanalytic_polynomialGraphOn hW (MvPolynomial.X i.castSucc)
  have h := globallySubanalytic_definable_preimage hW
    (fun j v => previousClockBase Q.center Q.side v j) htuple hC
  convert h using 1
  ext v
  constructor
  · intro hv
    exact ⟨⟨Q.center (Fin.init v) + Q.side * v (Fin.last a), hv⟩, hv⟩
  · exact fun hv => hv.2

theorem PreparedFamily.previousClockBase_center_definable
    (Q : PreparedFamily C f) (hC : GloballySubanalytic C) :
    GloballySubanalyticOn (previousClockBase Q.center Q.side ⁻¹' C)
      (fun v => Q.center (Fin.init v)) := by
  exact PreparedFamily.originalClockPoint_center_definable Q
    (PreparedFamily.previousClockBase_preimage_definable Q hC) (fun _ hv => hv)

#print axioms PreparedFamily.previousClockBase_preimage_definable
#print axioms PreparedFamily.previousClockBase_center_definable

end Hilbert16.ScalarSubdivision
