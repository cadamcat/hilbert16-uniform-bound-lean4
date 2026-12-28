import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.LogField
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.MixedLipschitz
/-!
# The undamped mixed model of a logarithmic annulus with separated rates

Profiles `X_j = χ_j τ^{a_j} u^{β_j}` have logarithmic rates
`ρ_j = a_j + β_j A₀`. With `κ = sign A₀` and the clock ratio `c = |A₀|`, the
left list holds the decaying profiles (`ρ_j < 0`), with intercept `-a_j` and
slope `-β_j κ`; the right list holds the growing ones, with intercept `a_j`
and slope `β_j κ`. Every profile is fast. The field is the drift-free
logarithmic field, centered at state zero.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric

variable {nL nR r k : ℕ}

/-- Left rate list: decaying profiles. -/
def logLeftRates (σ : Fin nL ⊕ Fin nR ≃ Fin r) (a β : Fin r → ℚ) (κ : ℚ) : MixedRateList where
  count := nL
  intercept := fun i => -a (σ (.inl i))
  slope := fun i => -(β (σ (.inl i)) * κ)
  fast := Finset.univ

/-- Right rate list: growing profiles, entered from the right endpoint. -/
def logRightRates (σ : Fin nL ⊕ Fin nR ≃ Fin r) (a β : Fin r → ℚ) (κ : ℚ) : MixedRateList where
  count := nR
  intercept := fun i => a (σ (.inr i))
  slope := fun i => β (σ (.inr i)) * κ
  fast := Finset.univ

theorem logLeftRates_rate (σ : Fin nL ⊕ Fin nR ≃ Fin r) (a β : Fin r → ℚ) (κ : ℚ) (c : ℝ)
    (i : Fin nL) :
    (logLeftRates σ a β κ).rate c i =
      -((a (σ (.inl i)) : ℝ) + (β (σ (.inl i)) : ℝ) * ((κ : ℝ) * c)) := by
  simp only [MixedRateList.rate, logLeftRates]
  push_cast
  ring

theorem logRightRates_rate (σ : Fin nL ⊕ Fin nR ≃ Fin r) (a β : Fin r → ℚ) (κ : ℚ) (c : ℝ)
    (i : Fin nR) :
    (logRightRates σ a β κ).rate c i =
      (a (σ (.inr i)) : ℝ) + (β (σ (.inr i)) : ℝ) * ((κ : ℝ) * c) := by
  simp only [MixedRateList.rate, logRightRates]
  push_cast
  ring

/-- Numerical data of a logarithmic mixed spec. -/
structure LogSpecData (nL nR r k : ℕ) where
  σ : Fin nL ⊕ Fin nR ≃ Fin r
  a : Fin r → ℚ
  β : Fin r → ℚ
  κ : ℚ
  factor : BoundedAnalyticField (k + r + 1)
  Amax : ℝ
  Amax_pos : 0 < Amax
  slope : ℝ
  slope_nonneg : 0 ≤ slope
  lower : ℝ
  lower_pos : 0 < lower
  fastL : Finset (Fin nL)
  fastR : Finset (Fin nR)
  left_fast : ∀ i ∈ fastL, lower ≤ (logLeftRates σ a β κ).rate slope i
  right_fast : ∀ i ∈ fastR, lower ≤ (logRightRates σ a β κ).rate slope i
  limit_pos : 0 < slope → (∀ i, 0 < (logLeftRates σ a β κ).rate slope i) ∧
    (∀ i, 0 < (logRightRates σ a β κ).rate slope i)
  zero_rates : slope = 0 →
    (∀ i, 0 ≤ (logLeftRates σ a β κ).intercept i ∧
      ((logLeftRates σ a β κ).intercept i = 0 → 0 < (logLeftRates σ a β κ).slope i)) ∧
    (∀ i, 0 ≤ (logRightRates σ a β κ).intercept i ∧
      ((logRightRates σ a β κ).intercept i = 0 → 0 < (logRightRates σ a β κ).slope i))
  stateRadius : ℝ
  stateRadius_pos : 0 < stateRadius
  parameterCenter : Space (k + 1)
  parameterRadius : ℝ
  parameterRadius_pos : 0 < parameterRadius
  profileRadius : ℝ
  profileRadius_pos : 0 < profileRadius
  room : ∀ (E : ComplexSpace nL) (H : ComplexSpace nR) (z : ℂ) (η : ComplexSpace (k + 1)),
    ‖E‖ < profileRadius → ‖H‖ < profileRadius → ‖z‖ < stateRadius →
    ‖η - complexify parameterCenter‖ < parameterRadius →
      Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η ∈
        (logField σ β factor Amax Amax_pos).domain
  flat : ∀ (E : ComplexSpace nL) (H : ComplexSpace nR) (z : ℂ) (η : ComplexSpace (k + 1)),
    ‖E‖ < profileRadius → ‖H‖ < profileRadius → ‖z‖ < stateRadius →
    ‖η - complexify parameterCenter‖ < parameterRadius →
    (∀ i ∈ fastL, E i = 0) → (∀ i ∈ fastR, H i = 0) →
      (logField σ β factor Amax Amax_pos).value
        (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η) = 0

/-- With every layer fast, flatness is vanishing at zero layers. -/
theorem logField_flat_univ (σ : Fin nL ⊕ Fin nR ≃ Fin r) (β : Fin r → ℚ)
    (F : BoundedAnalyticField (k + r + 1)) (Amax : ℝ) (hA : 0 < Amax)
    (E : ComplexSpace nL) (H : ComplexSpace nR) (z : ℂ) (η : ComplexSpace (k + 1))
    (hE : ∀ i ∈ (Finset.univ : Finset (Fin nL)), E i = 0)
    (hH : ∀ i ∈ (Finset.univ : Finset (Fin nR)), H i = 0) :
    (logField σ β F Amax hA).value
      (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η) = 0 := by
  have hE0 : E = 0 := funext fun i => hE i (Finset.mem_univ _)
  have hH0 : H = 0 := funext fun i => hH i (Finset.mem_univ _)
  subst hE0 hH0
  exact logField_zero σ β F Amax hA z η

/-- The undamped mixed spec of a logarithmic annulus. -/
def LogSpecData.spec (D : LogSpecData nL nR r k) : MixedSpec where
  damped := false
  left := { logLeftRates D.σ D.a D.β D.κ with fast := D.fastL }
  right := { logRightRates D.σ D.a D.β D.κ with fast := D.fastR }
  ordinaryDimension := k + 1
  field := logField D.σ D.β D.factor D.Amax D.Amax_pos
  slopeLimit := D.slope
  slopeLimit_nonnegative := D.slope_nonneg
  fastLower := D.lower
  fastLower_positive := D.lower_pos
  damped_rates := fun h => absurd h Bool.false_ne_true
  positive_limit_rates := fun _ h => D.limit_pos h
  zero_limit_rates := fun _ h => D.zero_rates h
  fast_rates := ⟨fun i hi => D.left_fast i hi, fun i hi => D.right_fast i hi⟩
  stateCenter := 0
  damped_center := fun h => absurd h Bool.false_ne_true
  stateRadius := D.stateRadius
  stateRadius_positive := D.stateRadius_pos
  parameterCenter := D.parameterCenter
  parameterRadius := D.parameterRadius
  parameterRadius_positive := D.parameterRadius_pos
  profileRadius := D.profileRadius
  profileRadius_positive := D.profileRadius_pos
  larger_room := by
    intro E H z η hE hH hz hη
    refine D.room E H z η hE hH ?_ hη
    simpa using hz
  fast_vanishing := by
    intro E H z η hE' hH' hz hη hE hH
    exact D.flat E H z η hE' hH' (by simpa using hz) hη hE hH

theorem LogSpecData.spec_damped (D : LogSpecData nL nR r k) : D.spec.damped = false := rfl

/-- Real values of the spec field at real block arguments. -/
theorem logField_realValue (σ : Fin nL ⊕ Fin nR ≃ Fin r) (β : Fin r → ℚ)
    (F : BoundedAnalyticField (k + r + 1)) (Amax : ℝ) (hA : 0 < Amax)
    (E : Space nL) (H : Space nR) (z : ℝ) (η : Space (k + 1)) :
    (logField σ β F Amax hA).realValue
      (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η) =
      η (Fin.last k) * (F.realValue (Fin.append (Fin.append (fun i => η (Fin.castSucc i))
        (logProfilesReal σ β E H z)) (fun _ : Fin 1 => (0 : ℝ))) -
        F.realValue (Fin.append (Fin.append (fun i => η (Fin.castSucc i)) (0 : Space r))
          (fun _ : Fin 1 => (0 : ℝ)))) := by
  have e0 : BoundedAnalyticField.realValue (logField σ β F Amax hA)
      (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η) =
      ((logField σ β F Amax hA).value (complexify
        (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η))).re := rfl
  rw [e0, complexify_mixedArgs, logField_value, logProfiles_complexify]
  have e1 : ∀ v : Space (k + r + 1), F.realValue v = (F.value (complexify v)).re := fun _ => rfl
  rw [e1, e1, complexify_append, complexify_append, complexify_append, complexify_append]
  have hη : (fun i => complexify η (Fin.castSucc i)) = complexify (fun i => η (Fin.castSucc i)) :=
    rfl
  have h0 : (complexify (fun _ : Fin 1 => (0 : ℝ))) = fun _ : Fin 1 => (0 : ℂ) := by
    funext; simp [complexify]
  have h00 : (complexify (0 : Space r)) = (0 : ComplexSpace r) := by
    funext; simp [complexify]
  rw [h0, h00, ← hη]
  have hl : complexify η (Fin.last k) = ((η (Fin.last k) : ℝ) : ℂ) := rfl
  rw [hl, Complex.re_ofReal_mul, Complex.sub_re]

#print axioms LogSpecData.spec
#print axioms logField_realValue

end Hilbert16.TerminalAnnuli
