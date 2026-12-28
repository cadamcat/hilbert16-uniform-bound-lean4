import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
/-! # Strong units retaining the quotient of scale and old clock -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

def scaleClockUnitFamily {s N : ℕ} (U : Fin ((N + 1) + 1) → Space s → ℝ) :
    Fin (N + 1) → Space s → ℝ :=
  Fin.snoc (fun k => U k.castSucc.castSucc)
    (fun y => U (Fin.last (N + 1)) y / U (Fin.last N).castSucc y)

/-- Combining the old clock unit with the reciprocal scale unit preserves
one common bounded complex domain and its real identities.
Source: 09-subdivision.tex:69–76,384–401. -/
def RealComplexStrongUnits.scaleClockQuotient {s N : ℕ}
    {U : Fin ((N + 1) + 1) → Space s → ℝ} (E : RealComplexStrongUnits U) :
    RealComplexStrongUnits (scaleClockUnitFamily U) := by
  let V : Fin (N + 1) → ComplexSpace s → ℂ :=
    Fin.snoc (fun k => E.value k.castSucc.castSucc)
      (fun z => E.value (Fin.last (N + 1)) z / E.value (Fin.last N).castSucc z)
  have hK : 0 ≤ E.bound := zero_le_one.trans E.bound_one
  have hKK : E.bound ≤ E.bound ^ 2 := by nlinarith [E.bound_one]
  refine {
    domain := E.domain
    domain_open := E.domain_open
    cube := E.cube
    value := V
    analytic := ?_
    nonzero := ?_
    real_eq := ?_
    bound := E.bound ^ 2
    bound_one := by nlinarith [E.bound_one]
    bounded := ?_
    all_real_eq := ?_ }
  · intro k
    refine Fin.lastCases ?_ (fun k => ?_) k
    · simp only [V, Fin.snoc_last]
      exact fun z hz => (E.analytic _ z hz).div (E.analytic _ z hz) (E.nonzero _ z hz)
    · simpa only [V, Fin.snoc_castSucc] using E.analytic k.castSucc.castSucc
  · intro k z hz
    refine Fin.lastCases ?_ (fun k => ?_) k
    · simp only [V, Fin.snoc_last]
      exact div_ne_zero (E.nonzero (Fin.last (N + 1)) z hz)
        (E.nonzero (Fin.last N).castSucc z hz)
    · simpa only [V, Fin.snoc_castSucc] using E.nonzero k.castSucc.castSucc z hz
  · intro k x hx
    refine Fin.lastCases ?_ (fun k => ?_) k
    · simp only [V, scaleClockUnitFamily, Fin.snoc_last, E.real_eq _ x hx, Complex.ofReal_div]
    · simpa only [V, scaleClockUnitFamily, Fin.snoc_castSucc] using E.real_eq k.castSucc.castSucc x hx
  · intro k z hz
    refine Fin.lastCases ?_ (fun k => ?_) k
    · simp only [V, Fin.snoc_last]
      constructor
      · rw [div_eq_mul_inv, norm_mul, pow_two]
        exact mul_le_mul (E.bounded (Fin.last (N + 1)) z hz).1
          (E.bounded (Fin.last N).castSucc z hz).2 (norm_nonneg _) hK
      · rw [inv_div, div_eq_mul_inv, norm_mul, pow_two]
        exact mul_le_mul (E.bounded (Fin.last N).castSucc z hz).1
          (E.bounded (Fin.last (N + 1)) z hz).2 (norm_nonneg _) hK
    · simp only [V, Fin.snoc_castSucc]
      exact ⟨(E.bounded k.castSucc.castSucc z hz).1.trans hKK,
        (E.bounded k.castSucc.castSucc z hz).2.trans hKK⟩
  · intro k x hx
    refine Fin.lastCases ?_ (fun k => ?_) k
    · simp only [V, scaleClockUnitFamily, Fin.snoc_last, E.all_real_eq _ x hx, Complex.ofReal_div]
    · simpa only [V, scaleClockUnitFamily, Fin.snoc_castSucc] using E.all_real_eq k.castSucc.castSucc x hx

theorem scaleClockQuotient_value_coefficient {s N : ℕ}
    {U : Fin ((N + 1) + 1) → Space s → ℝ} (E : RealComplexStrongUnits U)
    (k : Fin N) (z : ComplexSpace s) :
    E.scaleClockQuotient.value k.castSucc z = E.value k.castSucc.castSucc z := by
  simp only [RealComplexStrongUnits.scaleClockQuotient, Fin.snoc_castSucc]

theorem scaleClockQuotient_value_clock {s N : ℕ}
    {U : Fin ((N + 1) + 1) → Space s → ℝ} (E : RealComplexStrongUnits U)
    (z : ComplexSpace s) :
    E.scaleClockQuotient.value (Fin.last N) z =
      E.value (Fin.last (N + 1)) z / E.value (Fin.last N).castSucc z := by
  simp only [RealComplexStrongUnits.scaleClockQuotient, Fin.snoc_last]

#print axioms RealComplexStrongUnits.scaleClockQuotient
#print axioms scaleClockQuotient_value_coefficient
#print axioms scaleClockQuotient_value_clock

end Hilbert16.ScalarSubdivision
