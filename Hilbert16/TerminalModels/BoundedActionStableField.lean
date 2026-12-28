import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.BoundedActionField
import Hilbert16.TerminalModels.BoundedActionProfiles
import Hilbert16.TerminalModels.ComplexActionField
import Hilbert16.TerminalModels.ComplexActionProfiles
import Hilbert16.TerminalModels.ComplexActionRealField
import Hilbert16.TerminalModels.ComplexActionTime
import Hilbert16.TerminalModels.HolomorphicStableRoom
import Hilbert16.TerminalModels.StableKernel
/-! # Bounded holomorphic stable sources for the action alternatives -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set

theorem complexify_slowActionParameter {a n : ℕ} (p : Space a) (amplitude : Space n)
    (delta M : ℝ) :
    complexify (slowActionParameter p amplitude delta M) =
      slowActionParameter (complexify p) (complexify amplitude) (delta : ℂ) (M : ℂ) := by
  ext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;>
      simp only [complexify, slowActionParameter, Fin.append_left, Fin.append_right]
  · fin_cases i <;> simp [complexify, slowActionParameter]

theorem slowComplexActionArgument_product {a n : ℕ} (reverse : Bool)
    (p : ComplexSpace a) (amplitude : ComplexSpace n) (delta M t v : ℂ) :
    slowComplexActionArgument reverse
      (complexSlowArgument (slowActionParameter p amplitude delta M) t v) =
      ((delta, M), if reverse then 1 - t else t) := by
  have ht : Fin.append (fun _ : Fin 1 => t) (fun _ : Fin 1 => v) (0 : Fin 2) = t := by
    simpa only using! Fin.append_left (fun _ : Fin 1 => t) (fun _ : Fin 1 => v) (0 : Fin 1)
  cases reverse <;> simp [slowComplexActionArgument, complexSlowArgument,
    slowActionParameter, slowActionControl, slowActionTime, ht]

theorem slowComplexActionProfiles_zero {a n : ℕ} (reverse : Bool) (r : Fin n → ℝ)
    (p : ComplexSpace a) (delta M t v : ℂ) :
    slowComplexActionProfiles reverse r
      (complexSlowArgument (slowActionParameter p (0 : ComplexSpace n) delta M) t v) = 0 := by
  ext j
  simp [slowComplexActionProfiles, slowActionAmplitude, complexSlowArgument, slowActionParameter]

theorem slowComplexSourceArgument_zero {a n : ℕ} (reverse : Bool) (r : Fin n → ℝ)
    (p : ComplexSpace a) (delta M t v : ℂ) :
    slowComplexSourceArgument reverse r
      (complexSlowArgument (slowActionParameter p (0 : ComplexSpace n) delta M) t v) =
      Fin.append (Fin.append p (0 : ComplexSpace n)) (fun _ : Fin 1 => v) := by
  rw [slowComplexSourceArgument, slowComplexActionProfiles_zero]
  congr 2
  · ext j
    simp [slowActionOrdinary, complexSlowArgument, slowActionParameter]

theorem slowComplexActionDomain_base {a n : ℕ} (reverse : Bool) (r : Fin n → ℝ)
    (g : BoundedAnalyticField (a + n + 1)) (p : Space a)
    (hbase : complexify (Fin.append (Fin.append p (0 : Space n)) (fun _ : Fin 1 => 0)) ∈ g.domain)
    (delta M : ℝ) (hd : |delta| < 1 / 4) (hM : 0 ≤ M) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    complexSlowArgument (complexify (slowActionParameter p (0 : Space n) delta M)) (s : ℂ) 0 ∈
      slowComplexActionDomain reverse r g := by
  rw [complexify_slowActionParameter]
  have hzero : complexify (0 : Space n) = 0 := by ext j; simp [complexify]
  rw [hzero]
  constructor
  · rw [mem_preimage, slowComplexActionArgument_product]
    have htime := complexActionProfileDomain_real ((delta, M), actionClock reverse s)
      (boundedActionProfileDomain_physical delta M (actionClock reverse s) hd hM
        (actionClock_mem reverse hs))
    cases reverse <;> simpa only [actionComplexify, actionClock, Bool.false_eq_true,
      ite_false, ite_true, Complex.ofReal_sub, Complex.ofReal_one] using htime
  · rw [mem_preimage, slowComplexSourceArgument_zero]
    convert hbase using 1
    ext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;>
        simp only [Fin.append_left, Fin.append_right, complexify, Pi.zero_apply, Complex.ofReal_zero]
    · simp only [Fin.append_right, complexify, Complex.ofReal_zero]

structure BoundedActionStableField {a n : ℕ} (reverse : Bool) (r : Fin n → ℝ)
    (g : BoundedAnalyticField (a + n + 1)) (p : Space a) (delta M : ℝ) where
  field : BoundedAnalyticField (2 + (a + n + 2))
  value : field.value = slowComplexActionForcing reverse r g
  source_domain : field.domain ⊆ slowComplexActionDomain reverse r g
  radius : ℝ
  radius_positive : 0 < radius
  larger_room : ∀ (t v : ℂ) (η : ComplexSpace (a + n + 2)),
    (∃ s ∈ Icc (0 : ℝ) 1, ‖t - (s : ℂ)‖ < radius) → ‖v‖ < radius →
    ‖η - complexify (slowActionParameter p (0 : Space n) delta M)‖ < radius →
      complexSlowArgument η t v ∈ field.domain

/-- A genuine bounded holomorphic source field produces a stable forcing
with one full slow-time complex room about each bounded ordinary baseline.
The action length remains a separate unbounded damping argument.
Source: 10-terminal.tex:333–347. -/
theorem bounded_action_stable_field {a n : ℕ} (reverse : Bool) (r : Fin n → ℝ)
    (g : BoundedAnalyticField (a + n + 1)) (p : Space a)
    (hbase : complexify (Fin.append (Fin.append p (0 : Space n)) (fun _ : Fin 1 => 0)) ∈ g.domain)
    (delta M : ℝ) (hd : |delta| < 1 / 4) (hM : 0 ≤ M) :
    Nonempty (BoundedActionStableField reverse r g p delta M) := by
  obtain ⟨b, ρ, hb, hsource, hρ, hroom⟩ := holomorphic_stable_room
    (slowActionParameter p (0 : Space n) delta M) (slowComplexActionDomain reverse r g)
    (slowComplexActionDomain_open reverse r g) (slowComplexActionForcing reverse r g)
    (analyticOnNhd_slowComplexActionForcing reverse r g)
    (slowComplexActionForcing_real_values reverse r g)
    (slowComplexActionDomain_base reverse r g p hbase delta M hd hM)
  exact ⟨⟨b, hb, hsource, ρ, hρ, hroom⟩⟩

def BoundedActionStableField.stableSpec {a n : ℕ} {reverse : Bool} {r : Fin n → ℝ}
    {g : BoundedAnalyticField (a + n + 1)} {p : Space a} {delta M : ℝ}
    (b : BoundedActionStableField reverse r g p delta M) : StableSpec where
  ordinaryDimension := a + n + 2
  field := b.field
  stateRadius := b.radius
  stateRadius_positive := b.radius_positive
  parameterCenter := slowActionParameter p (0 : Space n) delta M
  parameterRadius := b.radius
  parameterRadius_positive := b.radius_positive
  timeSlack := b.radius
  timeSlack_positive := b.radius_positive
  larger_room := b.larger_room

#print axioms bounded_action_stable_field
#print axioms BoundedActionStableField.stableSpec

end Hilbert16.TerminalModels
