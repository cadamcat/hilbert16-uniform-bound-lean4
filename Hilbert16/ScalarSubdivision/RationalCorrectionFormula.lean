import Mathlib.Analysis.Analytic.Constructions
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.ScalarSubdivision.ComplexProductBounds
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ReciprocalCorrections
/-! # Independent rational correction formulas for prepared units -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

/-- A fixed numerator term and real/conjugate pole pattern select the
strong-unit slots used by the independent rational correction.
Source: 09-subdivision.tex:213–254. -/
structure RationalCorrectionData (s N q : ℕ) where
  leading : Fin s
  numerator : Fin N → Fin s
  modulus : Fin q → Fin s
  directionReal : Fin q → Fin s
  directionImag : Fin q → Fin s
  large : Fin q → Bool
  realPoles : Finset (Fin q)
  upperPoles : Finset (Fin q)

variable {s N q : ℕ}

def rationalPoleReal {K : Type*} [Field K] (C : RationalCorrectionData s N q)
    (V : Fin s → K) (D P : Fin q → K) (k : Fin q) : K :=
  D k * V (C.directionReal k) *
    (if C.large k then V (C.modulus k) else (V (C.modulus k))⁻¹) * P k

def rationalPoleImag {K : Type*} [Field K] (C : RationalCorrectionData s N q)
    (V : Fin s → K) (D P : Fin q → K) (k : Fin q) : K :=
  D k * V (C.directionImag k) *
    (if C.large k then V (C.modulus k) else -(V (C.modulus k))⁻¹) * P k

def rationalCorrectionFormula {K : Type*} [Field K] (C : RationalCorrectionData s N q)
    (V : Fin s → K) (Dre Dim : Fin q → K) (X : Fin N → K) (P : Fin q → K) : K :=
  (1 + ∑ k, X k * (V (C.numerator k) / V C.leading)) *
    ((∏ k ∈ C.realPoles, (1 - rationalPoleReal C V Dre P k)⁻¹) *
      (∏ k ∈ C.upperPoles,
        ((1 - rationalPoleReal C V Dre P k) ^ 2 + rationalPoleImag C V Dim P k ^ 2)⁻¹))

theorem rationalCorrectionFormula_zero {K : Type*} [Field K]
    (C : RationalCorrectionData s N q) (V : Fin s → K) (Dre Dim : Fin q → K) :
    rationalCorrectionFormula C V Dre Dim 0 0 = 1 := by
  simp [rationalCorrectionFormula, rationalPoleReal, rationalPoleImag]

theorem rationalCorrectionFormula_map {K L : Type*} [Field K] [Field L]
    (φ : K →+* L) (C : RationalCorrectionData s N q)
    (V : Fin s → K) (Dre Dim : Fin q → K) (X : Fin N → K) (P : Fin q → K) :
    φ (rationalCorrectionFormula C V Dre Dim X P) =
      rationalCorrectionFormula C (fun k => φ (V k)) (fun k => φ (Dre k))
        (fun k => φ (Dim k)) (fun k => φ (X k)) (fun k => φ (P k)) := by
  simp only [rationalCorrectionFormula, rationalPoleReal, rationalPoleImag,
    map_mul, map_add, map_one, map_sum, map_div₀, map_prod, map_inv₀, map_sub,
    map_pow, apply_ite, map_neg]

/-- The entire rational correction is holomorphic near zero pole
profiles for arbitrary independent direction and numerator coordinates.
Source: 09-subdivision.tex:223–261. -/
theorem rationalCorrectionFormula_analyticAt {m : ℕ} (C : RationalCorrectionData s N q)
    (V : Fin s → ComplexSpace m → ℂ) (Dre Dim P : Fin q → ComplexSpace m → ℂ)
    (X : Fin N → ComplexSpace m → ℂ) (z : ComplexSpace m)
    (hV : ∀ k, AnalyticAt ℂ (V k) z) (hn : ∀ k, V k z ≠ 0)
    (hDre : ∀ k, AnalyticAt ℂ (Dre k) z) (hDim : ∀ k, AnalyticAt ℂ (Dim k) z)
    (hX : ∀ k, AnalyticAt ℂ (X k) z) (hP : ∀ k, AnalyticAt ℂ (P k) z)
    (hP0 : ∀ k, P k z = 0) :
    AnalyticAt ℂ (fun w => rationalCorrectionFormula C (fun k => V k w)
      (fun k => Dre k w) (fun k => Dim k w) (fun k => X k w) (fun k => P k w)) z := by
  have hR (k : Fin q) : AnalyticAt ℂ (fun w =>
      rationalPoleReal C (fun l => V l w) (fun l => Dre l w) (fun l => P l w) k) z := by
    cases h : C.large k
    · simp only [rationalPoleReal, h, Bool.false_eq_true, ↓reduceIte]
      exact (((hDre k).mul (hV _)).mul ((hV _).inv (hn _))).mul (hP k)
    · simp only [rationalPoleReal, h, ↓reduceIte]
      exact (((hDre k).mul (hV _)).mul (hV _)).mul (hP k)
  have hI (k : Fin q) : AnalyticAt ℂ (fun w =>
      rationalPoleImag C (fun l => V l w) (fun l => Dim l w) (fun l => P l w) k) z := by
    cases h : C.large k
    · simp only [rationalPoleImag, h, Bool.false_eq_true, ↓reduceIte]
      exact (((hDim k).mul (hV _)).mul ((hV _).inv (hn _)).neg).mul (hP k)
    · simp only [rationalPoleImag, h, ↓reduceIte]
      exact (((hDim k).mul (hV _)).mul (hV _)).mul (hP k)
  have hR0 (k : Fin q) :
      rationalPoleReal C (fun l => V l z) (fun l => Dre l z) (fun l => P l z) k = 0 := by
    simp only [rationalPoleReal, hP0, mul_zero]
  have hI0 (k : Fin q) :
      rationalPoleImag C (fun l => V l z) (fun l => Dim l z) (fun l => P l z) k = 0 := by
    simp only [rationalPoleImag, hP0, mul_zero]
  have hnum : AnalyticAt ℂ (fun w => 1 + ∑ k, X k w * (V (C.numerator k) w / V C.leading w)) z :=
    analyticAt_const.add (Finset.analyticAt_fun_sum Finset.univ (fun k _ =>
      (hX k).mul ((hV _).div (hV _) (hn _))))
  have hreal : AnalyticAt ℂ (fun w => ∏ k ∈ C.realPoles,
      (1 - rationalPoleReal C (fun l => V l w) (fun l => Dre l w) (fun l => P l w) k)⁻¹) z := by
    apply Finset.analyticAt_fun_prod
    intro k _
    exact (analyticAt_const.sub (hR k)).inv (by
      change 1 - rationalPoleReal C (fun l => V l z) (fun l => Dre l z) (fun l => P l z) k ≠ 0
      rw [hR0]
      simp)
  have hupper : AnalyticAt ℂ (fun w => ∏ k ∈ C.upperPoles,
      ((1 - rationalPoleReal C (fun l => V l w) (fun l => Dre l w) (fun l => P l w) k) ^ 2 +
        rationalPoleImag C (fun l => V l w) (fun l => Dim l w) (fun l => P l w) k ^ 2)⁻¹) z := by
    apply Finset.analyticAt_fun_prod
    intro k _
    exact (((analyticAt_const.sub (hR k)).pow 2).add ((hI k).pow 2)).inv
      (by
        change (1 - rationalPoleReal C (fun l => V l z) (fun l => Dre l z) (fun l => P l z) k) ^ 2 +
          rationalPoleImag C (fun l => V l z) (fun l => Dim l z) (fun l => P l z) k ^ 2 ≠ 0
        rw [hR0, hI0]
        norm_num)
  exact hnum.mul (hreal.mul hupper)

#print axioms rationalCorrectionFormula_zero
#print axioms rationalCorrectionFormula_map
#print axioms rationalCorrectionFormula_analyticAt

end Hilbert16.ScalarSubdivision
