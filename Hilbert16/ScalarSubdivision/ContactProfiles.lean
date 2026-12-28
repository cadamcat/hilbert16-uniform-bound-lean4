import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.ContactBins
import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.ScalarSubdivision.RationalProfiles
/-! # Exact mixed profiles under the contact-clock change -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.Blueprint

def appendScalarProfiles {a : ℕ} (X Y : ScalarProfiles a) : ScalarProfiles a where
  count := X.count + Y.count
  coefficient := Fin.append X.coefficient Y.coefficient
  clockPower := Fin.append X.clockPower Y.clockPower
  statePower := Fin.append X.statePower Y.statePower
  nonconstant k := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simpa only [Fin.append_left] using X.nonconstant j
    · simpa only [Fin.append_right] using Y.nonconstant j

theorem appendScalarProfiles_value {a : ℕ} (X Y : ScalarProfiles a)
    (p : Space a) (τ u : ℝ) :
    (appendScalarProfiles X Y).value p τ u = Fin.append (X.value p τ u) (Y.value p τ u) := by
  funext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k <;>
    simp only [appendScalarProfiles, ScalarProfiles.value, Fin.append_left, Fin.append_right]

/-- The mixed profiles lose their clock powers when these powers are
absorbed into contact baselines. Their nonzero state powers remain.
Source: 09-subdivision.tex:122–137. -/
def contactMixedProfiles {a : ℕ} (X : ScalarProfiles a) (baseline : Space a → ℝ)
    (hs : ∀ j, X.statePower j ≠ 0) : ScalarProfiles a where
  count := X.count
  coefficient j p := X.coefficient j p * Real.rpow (baseline p) (X.clockPower j : ℝ)
  clockPower _ := 0
  statePower := X.statePower
  nonconstant j := Or.inr (hs j)

def contactClockProfiles {a : ℕ} (baseline : Space a → ℝ) : ScalarProfiles a where
  count := 1
  coefficient _ p := (baseline p)⁻¹
  clockPower _ := 1
  statePower _ := 0
  nonconstant _ := Or.inl (by norm_num)

theorem contactClockProfiles_value {a : ℕ} (baseline : Space a → ℝ)
    (p : Space a) (θ u : ℝ) (j : Fin 1) :
    (contactClockProfiles baseline).value p θ u j = θ / baseline p := by
  simp only [contactClockProfiles, ScalarProfiles.value, Rat.cast_one, Rat.cast_zero,
    Real.rpow_eq_pow, Real.rpow_one, Real.rpow_zero, mul_one]
  ring

theorem contactMixedProfiles_identity {a : ℕ} (X : ScalarProfiles a)
    (baseline : Space a → ℝ) (hs : ∀ j, X.statePower j ≠ 0) (p : Space a)
    {θ : ℝ} (ht : 0 < baseline p) (hθ : 0 < θ) (u : ℝ) (j : Fin X.count) :
    X.value p (baseline p + θ) u j =
      (contactMixedProfiles X baseline hs).value p θ u j *
        Real.rpow (1 + θ / baseline p) (X.clockPower j : ℝ) := by
  have hy : 0 < 1 + θ / baseline p := by positivity
  simp only [ScalarProfiles.value, contactMixedProfiles, Rat.cast_zero, Real.rpow_eq_pow,
    Real.rpow_zero, mul_one]
  rw [contact_clock_factorization ht, Real.mul_rpow ht.le hy.le]
  ring

/-- The contact-clock multiplier and every old profile are retained
exactly. The leading time power is one, and the remaining clock factors
depend only on the single small contact argument.
Source: 09-subdivision.tex:122–137. -/
theorem contact_profile_field_identity {a : ℕ} (X : ScalarProfiles a)
    (baseline : Space a → ℝ) (hs : ∀ j, X.statePower j ≠ 0) (p : Space a)
    {θ : ℝ} (ht : 0 < baseline p) (hθ : 0 < θ)
    (A power u : ℝ) (m : ℤ) (F : Space X.count → ℝ) :
    θ / (baseline p + θ) * (A * Real.rpow (baseline p + θ) power * u ^ m *
      F (X.value p (baseline p + θ) u)) =
      A * Real.rpow (baseline p) (power - 1) * θ * u ^ m *
        (Real.rpow (1 + θ / baseline p) (power - 1) *
          F (fun j => (contactMixedProfiles X baseline hs).value p θ u j *
            Real.rpow (1 + θ / baseline p) (X.clockPower j : ℝ))) := by
  have hargs : X.value p (baseline p + θ) u =
      fun j => (contactMixedProfiles X baseline hs).value p θ u j *
        Real.rpow (1 + θ / baseline p) (X.clockPower j : ℝ) :=
    funext (contactMixedProfiles_identity X baseline hs p ht hθ u)
  rw [hargs]
  calc
    _ = (θ / (baseline p + θ) * (A * Real.rpow (baseline p + θ) power)) * u ^ m *
        F (fun j => (contactMixedProfiles X baseline hs).value p θ u j *
          Real.rpow (1 + θ / baseline p) (X.clockPower j : ℝ)) := by
      simp only [mul_assoc]
      rfl
    _ = _ := by rw [contact_power_identity ht hθ]; ring

#print axioms contactMixedProfiles_identity
#print axioms contactClockProfiles_value
#print axioms contact_profile_field_identity

end Hilbert16.ScalarSubdivision
