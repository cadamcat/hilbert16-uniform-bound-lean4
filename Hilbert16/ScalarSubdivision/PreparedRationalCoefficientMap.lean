import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.PreparedClockData
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
/-! # Joint rational coefficients from actual simultaneous preparation -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic GloballySubanalyticOn)

variable {s M q : ℕ}

def preparedRationalUnitArguments
    (z : ComplexSpace ((s + ((M + 1) + (q + 1))) + 1)) : ComplexSpace s :=
  fun k => z (Fin.castAdd 1 (Fin.castAdd ((M + 1) + (q + 1)) k))

/-- The last prepared unit represents the old clock. Its reciprocal and
the orientation sign retain the exact Euler multiplier in the numerator.
Source: 09-subdivision.tex:78–105,384–401. -/
def preparedRationalCoefficientMap {U : Fin (((M + 1) + (q + 1)) + 1) → Space s → ℝ}
    (E : RealComplexStrongUnits U) (σ : ℝ)
    (z : ComplexSpace ((s + ((M + 1) + (q + 1))) + 1)) :
    ComplexSpace ((M + 1) + (q + 1) + 1) :=
  Fin.append (Fin.append
    (fun k : Fin (M + 1) => (σ : ℂ) /
      E.value (Fin.last ((M + 1) + (q + 1))) (preparedRationalUnitArguments z) *
      z (Fin.castAdd 1 (Fin.natAdd s (Fin.castAdd (q + 1) k))) *
      E.value (Fin.castAdd (q + 1) k).castSucc (preparedRationalUnitArguments z))
    (fun k : Fin (q + 1) =>
      z (Fin.castAdd 1 (Fin.natAdd s (Fin.natAdd (M + 1) k))) *
      E.value (Fin.natAdd (M + 1) k).castSucc (preparedRationalUnitArguments z)))
    (fun _ : Fin 1 => z (Fin.natAdd (s + ((M + 1) + (q + 1))) 0))

def preparedRationalRealMap (U : Fin (((M + 1) + (q + 1)) + 1) → Space s → ℝ) (σ : ℝ)
    (x : Space ((s + ((M + 1) + (q + 1))) + 1)) : Space ((M + 1) + (q + 1) + 1) :=
  let y : Space s := fun k => x (Fin.castAdd 1 (Fin.castAdd ((M + 1) + (q + 1)) k))
  Fin.append (Fin.append
    (fun k : Fin (M + 1) => σ / U (Fin.last ((M + 1) + (q + 1))) y *
      x (Fin.castAdd 1 (Fin.natAdd s (Fin.castAdd (q + 1) k))) * U (Fin.castAdd (q + 1) k).castSucc y)
    (fun k : Fin (q + 1) =>
      x (Fin.castAdd 1 (Fin.natAdd s (Fin.natAdd (M + 1) k))) * U (Fin.natAdd (M + 1) k).castSucc y))
    (fun _ : Fin 1 => x (Fin.natAdd (s + ((M + 1) + (q + 1))) 0))

theorem preparedRationalCoefficientMap_analytic
    {U : Fin (((M + 1) + (q + 1)) + 1) → Space s → ℝ} (E : RealComplexStrongUnits U) (σ : ℝ) :
    AnalyticOnNhd ℂ (preparedRationalCoefficientMap E σ)
      (preparedRationalUnitArguments ⁻¹' E.domain) := by
  intro z hz
  have hargs : AnalyticAt ℂ (preparedRationalUnitArguments (M := M) (q := q)) z :=
    AnalyticAt.pi (fun k => (ContinuousLinearMap.proj (R := ℂ) _).analyticAt z)
  have hunit (k) := (E.analytic k _ hz).comp hargs
  apply AnalyticAt.pi
  intro k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simp only [preparedRationalCoefficientMap, Fin.append_left]
      exact (((analyticAt_const.div (hunit _) (E.nonzero _ _ hz)).mul
        ((ContinuousLinearMap.proj (R := ℂ) _).analyticAt z)).mul (hunit _))
    · simp only [preparedRationalCoefficientMap, Fin.append_left, Fin.append_right]
      exact ((ContinuousLinearMap.proj (R := ℂ) _).analyticAt z).mul (hunit _)
  · simp only [preparedRationalCoefficientMap, Fin.append_right]
    exact (ContinuousLinearMap.proj (R := ℂ) _).analyticAt z

theorem preparedRationalCoefficientMap_real
    {U : Fin (((M + 1) + (q + 1)) + 1) → Space s → ℝ} (E : RealComplexStrongUnits U) (σ : ℝ)
    (x : Space ((s + ((M + 1) + (q + 1))) + 1))
    (hx : preparedRationalUnitArguments (complexify x) ∈ E.domain) :
    preparedRationalCoefficientMap E σ (complexify x) = complexify (preparedRationalRealMap U σ x) := by
  let y : Space s := fun k => x (Fin.castAdd 1 (Fin.castAdd ((M + 1) + (q + 1)) k))
  have hy : preparedRationalUnitArguments (complexify x) = complexify y := rfl
  have hreal (k) : E.value k (preparedRationalUnitArguments (complexify x)) = (U k y : ℂ) := by
    rw [hy]
    exact E.all_real_eq k y (hy ▸ hx)
  funext k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
      simp only [preparedRationalCoefficientMap, preparedRationalRealMap, complexify,
        Fin.append_left, Fin.append_right, hreal, Complex.ofReal_mul, Complex.ofReal_div, y]
  · simp only [preparedRationalCoefficientMap, preparedRationalRealMap, complexify, Fin.append_right]

#print axioms preparedRationalCoefficientMap_analytic
#print axioms preparedRationalCoefficientMap_real

end Hilbert16.ScalarSubdivision
