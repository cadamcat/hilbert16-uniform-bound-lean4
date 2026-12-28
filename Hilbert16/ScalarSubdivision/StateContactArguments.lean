import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.ContactArgumentMap
import Hilbert16.ScalarSubdivision.ContactBins
import Hilbert16.ScalarSubdivision.ContactComplexPowers
import Hilbert16.ScalarSubdivision.StateProfileArguments
/-! # Contact arguments with an independent state coordinate -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

def stateContactArguments {K : Type*} {n : ℕ} (y : Fin n → K) (w s : K) :
    Fin (n + 1 + 1) → K :=
  Fin.append (Fin.append y (fun _ : Fin 1 => w)) (fun _ : Fin 1 => s)

def stateContactParameter {K : Type*} {n : ℕ} (z : Fin (n + 1 + 1) → K) : K :=
  z (Fin.castAdd 1 (Fin.natAdd n 0))

def stateContactArgumentMap {n : ℕ} (r : Fin n → ℝ)
    (z : ComplexSpace (n + 1 + 1)) : ComplexSpace (n + 1) :=
  Fin.append (fun j => z (Fin.castAdd 1 (Fin.castAdd 1 j)) *
    contactComplexPower (r j) (stateContactParameter z))
    (fun _ : Fin 1 => z (Fin.natAdd (n + 1) 0))

def stateContactRealMap {n : ℕ} (r : Fin n → ℝ)
    (z : Space (n + 1 + 1)) : Space (n + 1) :=
  Fin.append (fun j => z (Fin.castAdd 1 (Fin.castAdd 1 j)) *
    Real.rpow (1 + stateContactParameter z) (r j))
    (fun _ : Fin 1 => z (Fin.natAdd (n + 1) 0))

theorem stateContactParameter_arguments {K : Type*} {n : ℕ}
    (y : Fin n → K) (w s : K) : stateContactParameter (stateContactArguments y w s) = w := by
  simp only [stateContactParameter, stateContactArguments, Fin.append_left, Fin.append_right]

theorem stateContactParameter_analytic {n : ℕ} (z : ComplexSpace (n + 1 + 1)) :
    AnalyticAt ℂ (stateContactParameter (n := n)) z :=
  (ContinuousLinearMap.proj (R := ℂ) _).analyticAt z

theorem stateContactArgumentMap_analytic {n : ℕ} (r : Fin n → ℝ)
    (z : ComplexSpace (n + 1 + 1)) (hz : ‖stateContactParameter z‖ < 1 / 2) :
    AnalyticAt ℂ (stateContactArgumentMap r) z := by
  apply AnalyticAt.pi
  intro j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [stateContactArgumentMap, Fin.append_left]
    exact ((ContinuousLinearMap.proj (R := ℂ) _).analyticAt z).mul
      ((contactComplexPower_analytic (r j) _
        (by simpa only [Metric.mem_ball, dist_zero_right] using hz)).comp
          (stateContactParameter_analytic z))
  · simp only [stateContactArgumentMap, Fin.append_right]
    exact (ContinuousLinearMap.proj (R := ℂ) _).analyticAt z

theorem stateContactArgumentMap_complexify {n : ℕ} (r : Fin n → ℝ)
    (x : Space (n + 1 + 1)) (hx : 0 ≤ 1 + stateContactParameter x) :
    stateContactArgumentMap r (complexify x) = complexify (stateContactRealMap r x) := by
  simp only [stateContactParameter] at hx
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [stateContactArgumentMap, stateContactRealMap, Fin.append_left,
      stateContactParameter, complexify]
    rw [contactComplexPower_real _ _ hx, Complex.ofReal_mul]
  · simp only [stateContactArgumentMap, stateContactRealMap, Fin.append_right, complexify]

/-- Setting only the contact argument to zero retains every ordinary
argument and the independent state. Source: 09-subdivision.tex:130–146. -/
theorem stateContactArgumentMap_zero {n : ℕ} (r : Fin n → ℝ)
    (y : ComplexSpace n) (s : ℂ) :
    stateContactArgumentMap r (stateContactArguments y 0 s) = Fin.append y (fun _ : Fin 1 => s) := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp only [stateContactArgumentMap, stateContactParameter, stateContactArguments,
      Fin.append_left, Fin.append_right, contactComplexPower_zero, mul_one]

theorem stateContactArguments_complexify {n : ℕ} (y : Space n) (w s : ℝ) :
    complexify (stateContactArguments y w s) =
      stateContactArguments (complexify y) (w : ℂ) (s : ℂ) := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp only [stateContactArguments, complexify, Fin.append_left, Fin.append_right]
  · simp only [stateContactArguments, complexify, Fin.append_right]

/-- Every old pure-time monomial is recovered exactly, while the state
is unchanged by contact reconstruction. Source: 09-subdivision.tex:122–146. -/
theorem stateContactArgumentMap_profiles {a n : ℕ} (b : Fin n → Space a → ℝ)
    (r : Fin n → ℚ) (p : Space a) {t θ : ℝ} (ht : 0 < t) (hθ : 0 < θ) (s : ℝ) :
    stateContactArgumentMap (fun j => (r j : ℝ))
      (complexify (stateContactArguments (fun j => b j p * Real.rpow t (r j : ℝ)) (θ / t) s)) =
      complexify (Fin.append (fun j => b j p * Real.rpow (t + θ) (r j : ℝ))
        (fun _ : Fin 1 => s)) := by
  have hp : 0 < 1 + θ / t := by positivity
  rw [stateContactArgumentMap_complexify _ _ (by
    rw [stateContactParameter_arguments]
    exact hp.le)]
  congr 1
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [stateContactRealMap, stateContactParameter, stateContactArguments,
      Fin.append_left, Fin.append_right, Real.rpow_eq_pow]
    rw [contact_clock_factorization ht, Real.mul_rpow ht.le hp.le, mul_assoc]
  · simp only [stateContactRealMap, stateContactArguments, Fin.append_right]

#print axioms stateContactArgumentMap_analytic
#print axioms stateContactArgumentMap_complexify
#print axioms stateContactArgumentMap_zero
#print axioms stateContactArgumentMap_profiles

end Hilbert16.ScalarSubdivision
