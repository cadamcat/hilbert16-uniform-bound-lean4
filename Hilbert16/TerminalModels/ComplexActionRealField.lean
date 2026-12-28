import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.BoundedActionField
import Hilbert16.TerminalModels.BoundedActionProfiles
import Hilbert16.TerminalModels.BoundedActionTime
import Hilbert16.TerminalModels.ComplexActionField
import Hilbert16.TerminalModels.ComplexActionProfiles
import Hilbert16.TerminalModels.ComplexActionTime
/-! # Exact real restriction of the full bounded-action forcing -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set

def slowRealActionArgument {a n : ℕ} (reverse : Bool)
    (x : Space (2 + (a + n + 2))) : (ℝ × ℝ) × ℝ :=
  ((slowActionControl x 0, slowActionControl x 1), actionClock reverse (slowActionTime x))

def slowRealActionProfiles {a n : ℕ} (reverse : Bool) (r : Fin n → ℝ)
    (x : Space (2 + (a + n + 2))) : Space n := fun j =>
  slowActionAmplitude x j * (if r j ≤ 0 then
    boundedActionStartProfile (r j) (slowRealActionArgument reverse x) else
    boundedActionEndProfile (r j) (slowRealActionArgument reverse x))

def slowRealSourceArgument {a n : ℕ} (reverse : Bool) (r : Fin n → ℝ)
    (x : Space (2 + (a + n + 2))) : Space (a + n + 1) :=
  Fin.append (Fin.append (slowActionOrdinary x) (slowRealActionProfiles reverse r x))
    (fun _ : Fin 1 => slowActionState x)

def slowRealActionForcing {a n : ℕ} (reverse : Bool) (r : Fin n → ℝ)
    (g : BoundedAnalyticField (a + n + 1)) (x : Space (2 + (a + n + 2))) : ℝ :=
  actionOrientation reverse * boundedActionForcingCoefficient (slowRealActionArgument reverse x) *
    g.realValue (slowRealSourceArgument reverse r x)

theorem slowComplexActionArgument_real {a n : ℕ} (reverse : Bool)
    (x : Space (2 + (a + n + 2))) :
    slowComplexActionArgument reverse (complexify x) =
      actionComplexify (slowRealActionArgument reverse x) := by
  cases reverse <;> simp only [slowComplexActionArgument, slowRealActionArgument,
    actionClock, actionComplexify, slowActionControl, slowActionTime, complexify,
    Bool.false_eq_true, ite_false, ite_true, Complex.ofReal_sub, Complex.ofReal_one]

theorem slowComplexActionDomain_real_time {a n : ℕ} (reverse : Bool) (r : Fin n → ℝ)
    (g : BoundedAnalyticField (a + n + 1)) (x : Space (2 + (a + n + 2)))
    (hx : complexify x ∈ slowComplexActionDomain reverse r g) :
    slowRealActionArgument reverse x ∈ boundedActionProfileDomain := by
  have hcx : actionComplexify (slowRealActionArgument reverse x) ∈ complexActionProfileDomain := by
    simpa only [mem_preimage, slowComplexActionArgument_real] using hx.1
  refine ⟨(complexActionTimeDomain_real_iff _).mp hcx.1.1, ?_⟩
  have hp : 0 < (1 + ((slowRealActionArgument reverse x).1.2 : ℂ)).re := hcx.1.2
  simpa only [Complex.add_re, Complex.one_re, Complex.ofReal_re] using hp

theorem slowComplexActionProfiles_real {a n : ℕ} (reverse : Bool) (r : Fin n → ℝ)
    (x : Space (2 + (a + n + 2)))
    (hx : slowRealActionArgument reverse x ∈ boundedActionProfileDomain) :
    slowComplexActionProfiles reverse r (complexify x) =
      complexify (slowRealActionProfiles reverse r x) := by
  ext j
  change slowActionAmplitude (complexify x) j * (if r j ≤ 0 then
      complexActionStartProfile (r j) (slowComplexActionArgument reverse (complexify x)) else
      complexActionEndProfile (r j) (slowComplexActionArgument reverse (complexify x))) =
    (slowActionAmplitude x j * (if r j ≤ 0 then
      boundedActionStartProfile (r j) (slowRealActionArgument reverse x) else
      boundedActionEndProfile (r j) (slowRealActionArgument reverse x)) : ℝ)
  rw [Complex.ofReal_mul]
  rw [slowComplexActionArgument_real]
  split_ifs
  · rw [complexActionStartProfile_real _ _ hx.1]
    rfl
  · rw [complexActionEndProfile_real _ _ hx]
    rfl

theorem slowComplexSourceArgument_real {a n : ℕ} (reverse : Bool) (r : Fin n → ℝ)
    (x : Space (2 + (a + n + 2)))
    (hx : slowRealActionArgument reverse x ∈ boundedActionProfileDomain) :
    slowComplexSourceArgument reverse r (complexify x) =
      complexify (slowRealSourceArgument reverse r x) := by
  ext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp only [slowComplexSourceArgument, slowRealSourceArgument, complexify,
        Fin.append_left, slowActionOrdinary]
    · simpa only [slowComplexSourceArgument, slowRealSourceArgument, complexify,
        Fin.append_left, Fin.append_right] using congrFun (slowComplexActionProfiles_real reverse r x hx) k
  · simp only [slowComplexSourceArgument, slowRealSourceArgument, complexify,
      Fin.append_right, slowActionState]

/-- The holomorphic remainder is an extension of the exact real forcing,
with the full source field, coefficient and endpoint powers unchanged.
Source: 10-terminal.tex:333–347. -/
theorem slowComplexActionForcing_real {a n : ℕ} (reverse : Bool) (r : Fin n → ℝ)
    (g : BoundedAnalyticField (a + n + 1)) (x : Space (2 + (a + n + 2)))
    (hx : complexify x ∈ slowComplexActionDomain reverse r g) :
    slowComplexActionForcing reverse r g (complexify x) = (slowRealActionForcing reverse r g x : ℂ) := by
  have htime := slowComplexActionDomain_real_time reverse r g x hx
  have harg := slowComplexSourceArgument_real reverse r x htime
  have hroom : complexify (slowRealSourceArgument reverse r x) ∈ g.domain := by
    rw [← harg]
    exact hx.2
  have hg : g.value (complexify (slowRealSourceArgument reverse r x)) =
      (g.realValue (slowRealSourceArgument reverse r x) : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [complexify, Complex.ofReal_im] using! g.real_values _ hroom
  unfold slowComplexActionForcing slowRealActionForcing
  rw [slowComplexActionArgument_real, complexActionForcingCoefficient_real _ htime.1, harg, hg]
  simp only [Complex.ofReal_mul]

theorem slowComplexActionForcing_real_values {a n : ℕ} (reverse : Bool) (r : Fin n → ℝ)
    (g : BoundedAnalyticField (a + n + 1)) (x : Space (2 + (a + n + 2)))
    (hx : complexify x ∈ slowComplexActionDomain reverse r g) :
    (slowComplexActionForcing reverse r g (complexify x)).im = 0 := by
  rw [slowComplexActionForcing_real reverse r g x hx, Complex.ofReal_im]

#print axioms slowComplexActionForcing_real
#print axioms slowComplexActionForcing_real_values

end Hilbert16.TerminalModels
