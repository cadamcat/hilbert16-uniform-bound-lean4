import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.ContactBins
import Hilbert16.ScalarSubdivision.ContactComplexPowers
import Hilbert16.ScalarSubdivision.ContactProfiles
import Hilbert16.ScalarSubdivision.RealProfileNormalization
/-! # Independent analytic argument maps for contact-clock changes -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

def contactArgument {K : Type*} (n m : ℕ) (z : Fin (n + (1 + m)) → K) : K :=
  z (Fin.natAdd n (Fin.castAdd m (0 : Fin 1)))

def contactArgumentMap {n m : ℕ} (r : Fin n → ℝ) (a : Fin m → ℝ)
    (z : ComplexSpace (n + (1 + m))) : ComplexSpace (n + m) :=
  Fin.append
    (fun j => z (Fin.castAdd (1 + m) j) * contactComplexPower (r j) (contactArgument n m z))
    (fun j => z (Fin.natAdd n (Fin.natAdd 1 j)) *
      contactComplexPower (a j) (contactArgument n m z))

def contactRealArgumentMap {n m : ℕ} (r : Fin n → ℝ) (a : Fin m → ℝ)
    (z : Space (n + (1 + m))) : Space (n + m) :=
  Fin.append
    (fun j => z (Fin.castAdd (1 + m) j) * Real.rpow (1 + contactArgument n m z) (r j))
    (fun j => z (Fin.natAdd n (Fin.natAdd 1 j)) * Real.rpow (1 + contactArgument n m z) (a j))

theorem contactArgument_analytic {n m : ℕ} (z : ComplexSpace (n + (1 + m))) :
    AnalyticAt ℂ (contactArgument n m) z :=
  (ContinuousLinearMap.proj (R := ℂ) _).analyticAt z

theorem contactArgumentMap_analytic {n m : ℕ} (r : Fin n → ℝ) (a : Fin m → ℝ)
    (z : ComplexSpace (n + (1 + m))) (hz : ‖contactArgument n m z‖ < 1 / 2) :
    AnalyticAt ℂ (contactArgumentMap r a) z := by
  have hp (b : ℝ) : AnalyticAt ℂ
      (fun w => contactComplexPower b (contactArgument n m w)) z :=
    (contactComplexPower_analytic b _ (by simpa only [Metric.mem_ball, dist_zero_right] using hz)).comp
      (contactArgument_analytic z)
  apply AnalyticAt.pi
  intro j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp only [contactArgumentMap, Fin.append_left, Fin.append_right]
  · exact ((ContinuousLinearMap.proj (R := ℂ) _).analyticAt z).mul (hp (r j))
  · exact ((ContinuousLinearMap.proj (R := ℂ) _).analyticAt z).mul (hp (a j))

theorem contactArgumentMap_zero {n m : ℕ} (r : Fin n → ℝ) (a : Fin m → ℝ)
    (B : ComplexSpace n) :
    contactArgumentMap r a (Fin.append B (0 : ComplexSpace (1 + m))) = Fin.append B 0 := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp only [contactArgumentMap, contactArgument, Fin.append_left, Fin.append_right,
      Pi.zero_apply, contactComplexPower_zero, mul_one, zero_mul]

theorem contactArgumentMap_complexify {n m : ℕ} (r : Fin n → ℝ) (a : Fin m → ℝ)
    (x : Space (n + (1 + m))) (hx : 0 ≤ 1 + contactArgument n m x) :
    contactArgumentMap r a (complexify x) = complexify (contactRealArgumentMap r a x) := by
  dsimp only [contactArgument] at hx
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp only [contactArgumentMap, contactRealArgumentMap, complexify,
      Fin.append_left, Fin.append_right, contactArgument]
  · rw [contactComplexPower_real _ _ hx, Complex.ofReal_mul]
  · rw [contactComplexPower_real _ _ hx, Complex.ofReal_mul]

theorem contactRealArgumentMap_profiles {a n : ℕ} (b : Fin n → Space a → ℝ)
    (r : Fin n → ℚ) (X : ScalarProfiles a) (baseline : Space a → ℝ)
    (hs : ∀ j, X.statePower j ≠ 0) (p : Space a) {θ : ℝ}
    (ht : 0 < baseline p) (hθ : 0 < θ) (u : ℝ) :
    contactRealArgumentMap (fun j => (r j : ℝ)) (fun j => (X.clockPower j : ℝ))
      (Fin.append (fun j => b j p * Real.rpow (baseline p) (r j : ℝ))
        ((appendScalarProfiles (contactClockProfiles baseline)
          (contactMixedProfiles X baseline hs)).value p θ u)) =
      Fin.append (fun j => b j p * Real.rpow (baseline p + θ) (r j : ℝ))
        (X.value p (baseline p + θ) u) := by
  dsimp only [appendScalarProfiles, contactClockProfiles, contactMixedProfiles, ScalarProfiles.value]
  have hc : (baseline p)⁻¹ * θ = θ / baseline p := by ring
  have hy : 0 < 1 + θ / baseline p := by positivity
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp only [contactRealArgumentMap, contactArgument, ScalarProfiles.value, Fin.append_left, Fin.append_right,
      Rat.cast_one, Rat.cast_zero, Real.rpow_eq_pow, Real.rpow_one, Real.rpow_zero, mul_one, hc]
  all_goals
    rw [contact_clock_factorization ht, Real.mul_rpow ht.le hy.le]
    ring

#print axioms contactArgumentMap_analytic
#print axioms contactArgumentMap_zero
#print axioms contactArgumentMap_complexify
#print axioms contactRealArgumentMap_profiles

end Hilbert16.ScalarSubdivision
