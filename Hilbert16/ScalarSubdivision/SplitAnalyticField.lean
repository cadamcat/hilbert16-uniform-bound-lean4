import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.AnalyticFieldProfiles
import Hilbert16.ScalarSubdivision.ProfileNormalization
import Hilbert16.ScalarSubdivision.PureTimeSplit
import Hilbert16.ScalarSubdivision.RealProfileNormalization
/-! # Bounded analytic fields after splitting pure-time coordinates -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

theorem splitArgumentMap_complexify {n m : ℕ} (r : Fin n → ℚ) (x : Space (n + (n + m))) :
    splitArgumentMap r (complexify x) = complexify (splitArgumentMap r x) := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · by_cases h : r j = 0 <;>
      simp only [splitArgumentMap, reconstructPureArguments, complexify,
        Fin.append_left, h, ↓reduceIte]
  · simp only [splitArgumentMap, complexify, Fin.append_right]

theorem splitArgumentMap_analytic {n m : ℕ} (r : Fin n → ℚ)
    (z : ComplexSpace (n + (n + m))) : AnalyticAt ℂ (splitArgumentMap (m := m) r) z := by
  apply AnalyticAt.pi
  intro j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · by_cases h : r j = 0
    · simp only [splitArgumentMap, reconstructPureArguments, Fin.append_left, h, ↓reduceIte]
      exact (ContinuousLinearMap.proj (R := ℂ) _).analyticAt z
    · simp only [splitArgumentMap, reconstructPureArguments, Fin.append_left, h, ↓reduceIte]
      exact (ContinuousLinearMap.proj (R := ℂ) _).analyticAt z
  · simp only [splitArgumentMap, Fin.append_right]
    exact (ContinuousLinearMap.proj (R := ℂ) _).analyticAt z

/-- Coordinate selection preserves the original function and bound on
the actual inverse-image domain. Source: 09-subdivision.tex:233–261. -/
def splitPureField {n m : ℕ} (E : BoundedAnalyticField (n + m)) (r : Fin n → ℚ) :
    BoundedAnalyticField (n + (n + m)) where
  domain := splitArgumentMap r ⁻¹' E.domain
  domain_open := E.domain_open.preimage
    (continuous_iff_continuousAt.mpr (fun z => (splitArgumentMap_analytic r z).continuousAt))
  value z := E.value (splitArgumentMap r z)
  analytic z hz := (E.analytic _ hz).comp (splitArgumentMap_analytic r z)
  bound := E.bound
  bound_positive := E.bound_positive
  bounded z hz := E.bounded _ hz
  real_values x hx := by
    change (E.value (splitArgumentMap r (complexify x))).im = 0
    rw [splitArgumentMap_complexify]
    change splitArgumentMap r (complexify x) ∈ E.domain at hx
    rw [splitArgumentMap_complexify] at hx
    exact E.real_values _ hx

theorem splitPureField_realValue {n m : ℕ} (E : BoundedAnalyticField (n + m))
    (r : Fin n → ℚ) (x : Space (n + (n + m))) :
    (splitPureField E r).realValue x = E.realValue (splitArgumentMap r x) := by
  change (E.value (splitArgumentMap r (complexify x))).re = _
  rw [splitArgumentMap_complexify]
  rfl

/-- Exact real normalization needs reality and nonvanishing only at the
zero-profile baseline. Its algebraic identity holds for every profile
tuple. Source: 09-subdivision.tex:238–261. -/
theorem normalizedField_factorization_at_baseline {n m : ℕ}
    (E G : BoundedAnalyticField (n + m)) (hG : G.value = normalizedProfileValue E)
    (y : Space n) (X : Space m)
    (hb : complexify (Fin.append y (0 : Space m)) ∈ E.domain)
    (hn : E.value (complexify (Fin.append y (0 : Space m))) ≠ 0) :
    fieldProfileValue E y X = fieldProfileValue E y 0 * fieldProfileValue G y X := by
  have hbase : profileBase n m (complexify (Fin.append y X)) =
      complexify (Fin.append y (0 : Space m)) := by
    rw [complexify_append, profileBase_append, complexify_append, complexify_zero]
  have hreal : (E.value (profileBase n m (complexify (Fin.append y X)))).im = 0 := by
    rw [hbase]
    exact E.real_values _ hb
  have h := congrArg Complex.re (normalizedProfileValue_factorization E
    (complexify (Fin.append y X)) (by rwa [hbase]))
  rw [Complex.mul_re, hreal, zero_mul, sub_zero, hbase, ← hG] at h
  exact h

#print axioms splitArgumentMap_analytic
#print axioms splitPureField
#print axioms normalizedField_factorization_at_baseline

end Hilbert16.ScalarSubdivision
