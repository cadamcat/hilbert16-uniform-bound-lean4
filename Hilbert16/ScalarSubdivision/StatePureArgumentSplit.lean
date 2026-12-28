import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.PureTimeSplit
import Hilbert16.ScalarSubdivision.StateProfileArguments
/-! # Splitting pure-time arguments while retaining the state coordinate -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

def statePureArgumentMap {K : Type*} {n : ℕ} (r : Fin n → ℚ)
    (z : Fin (n + n + 1) → K) : Fin (n + 1) → K :=
  Fin.append (reconstructPureArguments r
    (fun k => z (Fin.castAdd 1 (Fin.castAdd n k)))
    (fun k => z (Fin.castAdd 1 (Fin.natAdd n k))))
    (fun _ : Fin 1 => z (Fin.natAdd (n + n) 0))

theorem statePureArgumentMap_analytic {n : ℕ} (r : Fin n → ℚ)
    (z : ComplexSpace (n + n + 1)) : AnalyticAt ℂ (statePureArgumentMap r) z := by
  apply AnalyticAt.pi
  intro k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · by_cases h : r k = 0 <;>
      simp only [statePureArgumentMap, reconstructPureArguments, Fin.append_left, h, ↓reduceIte] <;>
      exact (ContinuousLinearMap.proj (R := ℂ) _).analyticAt z
  · simp only [statePureArgumentMap, Fin.append_right]
    exact (ContinuousLinearMap.proj (R := ℂ) _).analyticAt z

theorem statePureArgumentMap_complexify {n : ℕ} (r : Fin n → ℚ) (x : Space (n + n + 1)) :
    statePureArgumentMap r (complexify x) = complexify (statePureArgumentMap r x) := by
  funext k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · by_cases h : r k = 0 <;>
      simp only [statePureArgumentMap, reconstructPureArguments, complexify, Fin.append_left, h, ↓reduceIte]
  · simp only [statePureArgumentMap, complexify, Fin.append_right]

/-- Actual ordinary slots and pure-time profiles reconstruct every old
monomial argument and leave the current state unchanged.
Source: 09-subdivision.tex:384–401. -/
theorem statePureArgumentMap_profiles {a n : ℕ} (b : Fin n → Space a → ℝ) (r : Fin n → ℚ)
    (p : Space a) (τ z : ℝ) :
    statePureArgumentMap r (stateProfileArguments (ordinaryPureData b r p)
      ((pureTimeProfiles b r).value p τ 1) z) =
      Fin.append (fun k => b k p * Real.rpow τ (r k : ℝ)) (fun _ : Fin 1 => z) := by
  funext k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · by_cases h : r k = 0 <;>
      simp only [statePureArgumentMap, stateProfileArguments, reconstructPureArguments,
        ordinaryPureData, pureTimeProfiles, ScalarProfiles.value, Fin.append_left,
        Fin.append_right, h, ↓reduceIte, Rat.cast_zero, Real.rpow_eq_pow, Real.rpow_zero,
        Real.one_rpow, mul_one]
  · simp only [statePureArgumentMap, stateProfileArguments, Fin.append_right]

#print axioms statePureArgumentMap_analytic
#print axioms statePureArgumentMap_complexify
#print axioms statePureArgumentMap_profiles

end Hilbert16.ScalarSubdivision
